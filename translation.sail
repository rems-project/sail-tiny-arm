$ifdef SYSTEM_TINY_ARM
struct Permissions = {
  allow_read : bool,
  allow_write : bool,
  allow_unprivileged_data : bool,
  allow_unprivileged_exec : bool, // also just "allow_exec" in single EL translation regimes
  allow_privileged_exec : bool,
}

function extract_perms_table(descriptor : bits(64)) -> Permissions = {
  let ap_table = descriptor[62..61];

  return struct {
    allow_read = true,
    allow_write = ap_table[1] == 0b0,
    allow_unprivileged_data = ap_table[0] == 0b0,
    allow_unprivileged_exec = descriptor[60] == 0b0,
    allow_privileged_exec = descriptor[59] == 0b0,
  }
}

function extract_perms_leaf(descriptor : bits(64)) -> Permissions = {
  let ap = descriptor[7..6];

  return struct {
    allow_read = true,
    allow_write = ap[1] == 0b0,
    allow_unprivileged_data = ap[0] == 0b1,
    allow_unprivileged_exec = descriptor[54] == 0b0,
    allow_privileged_exec = descriptor[53] == 0b0,
  }
}

function extract_s2_perms_leaf(descriptor : bits(64)) -> Permissions = {
  let s2ap = descriptor[7..6];
  let (allow_privileged_exec, allow_unprivileged_exec) : (bool, bool) =
    match descriptor[54..53] {
      0b00 => (true, true),
      0b01 => (false, true),
      0b10 => (false, false),
      0b11 => (true, false),
    };

  return struct {
    allow_read = s2ap[0] == 0b1,
    allow_write = s2ap[1] == 0b1,
    allow_unprivileged_data = true,
    allow_unprivileged_exec = allow_unprivileged_exec,
    allow_privileged_exec = allow_privileged_exec,
  }
}

function leaf_access_flag_set(descriptor : bits(64)) -> bool = {
  descriptor[10] == 0b1
}

function leaf_dirty_bit_set(descriptor : bits(64)) -> bool = {
  descriptor[51] == 0b1
}

function create_AccessDescriptorTTW (toplevel : bool, varange : VARange) -> AccessDescriptor = {
  var accdesc : AccessDescriptor = base_AccessDescriptor(AccessType_TTW);
  accdesc.el = CurrentEL;
  accdesc.read = true;
  accdesc.toplevel = toplevel;
  accdesc.varange = varange;
  return(accdesc)
}

function effective_e2h () -> bool = HCR_EL2[34] == 0b1
function effective_tge () -> bool = HCR_EL2[27] == 0b1

function translation_regime (el : bits(2)) -> Regime =
  match el {
    0b10 => if effective_e2h() then Regime_EL20 else Regime_EL2,
    0b00 => if effective_e2h() & effective_tge() then Regime_EL20 else Regime_EL10,
    0b01 => Regime_EL10,
    0b11 => fail("EL3 not supported")
  }

function stage1_enabled (regime : Regime) -> bool =
  if regime == Regime_EL10 then
    not_bool(effective_tge()) & (SCTLR_EL1[0] == 0b1)
  else if regime == Regime_EL2 | regime == Regime_EL20 then
    SCTLR_EL2[0] == 0b1
  else fail("Unsupported translation regime")

function stage2_enabled (regime : Regime) -> bool =
  regime == Regime_EL10 & not_bool(effective_e2h() & effective_tge()) & (HCR_EL2[0] == 0b1)

function get_VARange (va : bits(64)) -> VARange = {
  if va[48] == 0b0 then {
    VARange_LOWER
  } else {
    VARange_UPPER
  }
}

function regime_varange (regime : Regime, va : bits(64)) -> VARange =
  if regime == Regime_EL2 then VARange_LOWER
  else if regime == Regime_EL10 | regime == Regime_EL20 then get_VARange(va)
  else fail("Unsupported translation regime")

function va_out_of_range (regime : Regime, va : bits(64)) -> bool =
  if regime == Regime_EL2 then va[63..48] != 0x0000
  else if regime == Regime_EL10 | regime == Regime_EL20 then
    not_bool(va[63..48] == 0x0000 | va[63..48] == 0xFFFF)
  else fail("Unsupported translation regime")

function ipa_out_of_range (ipa : bits(64)) -> bool = {
  ipa[63..48] != 0x0000
}

function get_ttbr (regime : Regime, varange : VARange) -> bits(64) =
  match (regime, varange) {
    (Regime_EL10, VARange_LOWER) => TTBR0_EL1,
    (Regime_EL10, VARange_UPPER) => TTBR1_EL1,
    (Regime_EL20, VARange_LOWER) => TTBR0_EL2,
    (Regime_EL20, VARange_UPPER) => TTBR1_EL2,
    (Regime_EL2, _) => TTBR0_EL2,
    _ => fail("Unsupported translation regime")
  }

function get_translation_base_address (regime : Regime, varange : VARange) -> bits(56) = {
  let ttbr : bits(64) = get_ttbr(regime, varange);
  var baddr = sail_zeros(56);
  baddr[47 .. 5] = ttbr[47 .. 5];
  return baddr
}

function get_s2_translation_base_address () -> bits(56) = {
  var baddr = sail_zeros(56);
  baddr[47 .. 12] = VTTBR_EL2[47 .. 12];
  return baddr
}

function ASID_read (regime : Regime) -> bits(16) =
  match regime {
    Regime_EL10 => slice(if TCR_EL1[22] == 0b0 then TTBR0_EL1 else TTBR1_EL1, 48, 16),
    Regime_EL20 => slice(if TCR_EL2[22] == 0b0 then TTBR0_EL2 else TTBR1_EL2, 48, 16),
    Regime_EL2 => 0x0000,
    _ => fail("Unsupported translation regime")
  }

function VMID_read () -> bits(16) = {
  slice(VTTBR_EL2, 48, 16)
}

function is_fault (addrdesc : AddressDescriptor) -> bool = {
  match addrdesc.fault.statuscode {
    Fault_None => false,
    _ => true
  }
}

/* If it returns true, the access is allowed */
function check_permission (
  regime : Regime,
  perms : Permissions,
  accdesc : AccessDescriptor
) -> bool = {
  let at_el0 = accdesc.el == 0b00;

  if accdesc.acctype == AccessType_IFETCH then {
    if regime == Regime_EL2 | at_el0 then {
      return perms.allow_unprivileged_exec;
    } else {
      return perms.allow_privileged_exec;
    }
  };

  if accdesc.read & not_bool(perms.allow_read) then {
    return false;
  };

  if accdesc.write & not_bool(perms.allow_write) then {
    return false;
  };

  if at_el0 & not_bool(perms.allow_unprivileged_data) then {
    return false;
  };

  return true;
}

function get_TTEntryAddress (level : range(0, 3), ia : bits(64), baseaddress : bits(56)) -> bits(56) = {
  let 'stride = 9;
  let 'lsb = (3 - level) * stride + 12;
  let 'msb = lsb + stride - 1;
  let index = sail_zero_extend(ia[msb .. lsb] @ sail_zeros(3), 56);
  let descaddress : bits(56) = baseaddress | index;
  return descaddress
}

function decode_desc_type(descriptor : bits(64), level : int) -> DescriptorType = {
  if descriptor[0] == 0b0 then {
    return(DescriptorType_Invalid)
  } else {
    if descriptor[1] == 0b1 then {
      if level == 3 then {
        DescriptorType_Leaf
      } else {
        DescriptorType_Table
      }
    } else if descriptor[1] == 0b0 then { // The descriptor is a block
      if (level == 1 | level == 2) then {
        DescriptorType_Leaf
      } else {
        DescriptorType_Invalid
      }
    } else {
      DescriptorType_Invalid
    }
  }
}

function s2_pgt_walk(
  ipa : bits(64),
  accdesc : AccessDescriptor
) -> AddressDescriptor = {
  var addrdesc = base_AddressDescriptor(accdesc);
  addrdesc.vaddress = ipa;
  addrdesc.fault.write = accdesc.write;
  addrdesc.fault.secondstage = true;
  addrdesc.fault.s2fs1walk = accdesc.acctype == AccessType_TTW;
  addrdesc.fault.ipaddress.address = truncate(ipa, 56);

  if ipa_out_of_range(ipa) then {
    addrdesc.fault.statuscode = Fault_Translation;
    addrdesc.fault.level = 0;
    return addrdesc
  };

  let baseaddress = get_s2_translation_base_address();
  var descaddress = get_TTEntryAddress(0, ipa, baseaddress);

  foreach (level from 0 to 3) {
    addrdesc.fault.level = level;

    let walkaccess = create_AccessDescriptorTTW(level == 0, VARange_LOWER);
    let descriptor = read_memory(8, descaddress, walkaccess);

    match decode_desc_type(descriptor, level) {
      DescriptorType_Table => {
        // Stage 2 table descriptors do not carry hierarchical permission bits.
        let next_baseaddress = 0x00 @ descriptor[47..12] @ 0x000;
        assert (level < 3, "Table entry at level 3");
        descaddress = get_TTEntryAddress(level + 1, ipa, next_baseaddress);
        ()
      },
      DescriptorType_Leaf => {
        // ASL checks the access flag before leaf permission checks.
        if not_bool(leaf_access_flag_set(descriptor)) then {
          addrdesc.fault.statuscode = Fault_AccessFlag;
          return addrdesc
        };

        if leaf_dirty_bit_set(descriptor) then {
          fail("Dirty bit set in Stage 2 translation descriptor")
        };

        let perms = extract_s2_perms_leaf(descriptor);
        if not_bool(check_permission(Regime_EL10, perms, accdesc)) then {
          addrdesc.fault.statuscode = Fault_Permission;
          if accdesc.acctype == AccessType_GPR & accdesc.read & not_bool(perms.allow_read) then {
            addrdesc.fault.write = false;
          };
          return addrdesc
        };

        let offset = 12 + (3 - level) * 9;
        let out_pa = 0x00 @ descriptor[47..offset] @ ipa[offset - 1 .. 0];
        addrdesc.fault = base_FaultRecord(accdesc);
        addrdesc.paddress.address = out_pa;
        addrdesc.tlbcontext.includes_s2_name = true;
        addrdesc.tlbcontext.ia = ipa;
        addrdesc.tlbcontext.level = level;
        return addrdesc
      },
      DescriptorType_Invalid => {
        addrdesc.fault.statuscode = Fault_Translation;
        return addrdesc
      }
    }
  };
  exit()
}

// Perform a Stage 2 translation, bracketing the walk with TranslationStage_S2
// start/end events. Used both for standalone Stage 2 and for Stage 2 walks
// inside a combined Stage 1 + Stage 2 translation.
function translate_s2(
  outer : TranslationStartInfo,
  s2_cnp : bits(1),
  ipa : bits(64),
  size : int,
  accdesc : AccessDescriptor
) -> AddressDescriptor = {
  let tsi = {
    outer with
    stage = TranslationStage_S2,
    va = ipa,
    size = size,
    accdesc = accdesc,
    asid = 0x0000,
    cnp = s2_cnp
  };
  sail_translation_start(tsi);
  var addrdesc = s2_pgt_walk(ipa, accdesc);
  addrdesc.tlbcontext.regime = tsi.regime;
  addrdesc.tlbcontext.vmid = tsi.vmid;
  addrdesc.tlbcontext.asid = tsi.asid;
  addrdesc.tlbcontext.cnp = tsi.cnp;
  sail_translation_end(addrdesc);

  // Preserve the original VA and fault attribution when returning to the
  // enclosing walk.
  addrdesc.vaddress = outer.va;
  if is_fault(addrdesc) & accdesc.acctype == AccessType_TTW then {
    addrdesc.fault.access = outer.accdesc;
    addrdesc.fault.write = outer.accdesc.write;
  };
  return addrdesc
}

function pgt_walk(tsi : TranslationStartInfo, s2_cnp : option(bits(1))) -> AddressDescriptor = {
  let regime = tsi.regime;
  let va = tsi.va;
  let accdesc = tsi.accdesc;
  // Address descriptor to be returned from the page table walk
  var addrdesc = base_AddressDescriptor(accdesc);
  addrdesc.vaddress = va;
  addrdesc.fault.write = accdesc.write;

  if va_out_of_range(regime, va) then {
    addrdesc.fault.statuscode = Fault_Translation;
    return addrdesc
  };

  let varange = regime_varange(regime, va);
  let baseaddress = get_translation_base_address(regime, varange);
  var descaddress = get_TTEntryAddress(0, va, baseaddress);

  foreach (level from 0 to 3) {
    addrdesc.fault.level = level;

    let walkaccess = create_AccessDescriptorTTW(level == 0, varange);
    let desc_pa : bits(56) =
      match s2_cnp {
        Some(cnp) => {
          let s2_walkdesc = translate_s2(tsi, cnp, sail_zero_extend(descaddress, 64), 8, walkaccess);
          if is_fault(s2_walkdesc) then {
            return s2_walkdesc
          };
          s2_walkdesc.paddress.address
        },
        None() => descaddress
      };
    let descriptor = read_memory(8, desc_pa, walkaccess);

    match decode_desc_type(descriptor, level) {
      DescriptorType_Table => {
        let perms = extract_perms_table(descriptor);
        if not_bool(check_permission(regime, perms, accdesc)) then {
          addrdesc.fault.statuscode = Fault_Permission;
          return addrdesc
        };

        let next_baseaddress = 0x00 @ descriptor[47..12] @ 0x000;
        assert (level < 3, "Table entry at level 3");
        descaddress = get_TTEntryAddress(level + 1, va, next_baseaddress);
        ()
      },
      DescriptorType_Leaf => {
        // ASL checks the access flag before leaf permission checks.
        if not_bool(leaf_access_flag_set(descriptor)) then {
          addrdesc.fault.statuscode = Fault_AccessFlag;
          return addrdesc
        };

        if leaf_dirty_bit_set(descriptor) then {
          fail("Dirty bit set in translation descriptor")
        };

        let perms = extract_perms_leaf(descriptor);
        if not_bool(check_permission(regime, perms, accdesc)) then {
          addrdesc.fault.statuscode = Fault_Permission;
          return addrdesc
        };

        let offset = 12 + (3 - level) * 9;
        let out_pa = 0x00 @ descriptor[47..offset] @ va[offset - 1 .. 0];
        addrdesc.paddress.address = out_pa;
        addrdesc.tlbcontext.includes_s1_name = true;
        addrdesc.tlbcontext.ia = va;
        addrdesc.tlbcontext.level = level;
        addrdesc.tlbcontext.nG = if regime == Regime_EL2 then 0b0 else descriptor[11..11];
        return addrdesc
      },
      DescriptorType_Invalid => {
        addrdesc.fault.statuscode = Fault_Translation;
        return addrdesc
      }
    }
  };
  exit()
}

// Assumes ELR and ESR already written
function take_exception(target_el : bits(2), fault : option(FaultRecord)) -> unit = {

  /* Declare the exception to the concurrent model (no-op otherwise) */
  sail_take_exception(fault);

  let source_el = CurrentEL;

  /* Determine vector offset based on source EL */
  let vect_offset : bits(12) =
    if source_el == target_el then {
      if SPSel == 0b0 then 0x000 else 0x200
    } else {
      0x400
    };

  let spsr_val = sail_zeros(32)@NZCV@sail_zeros(18)@DAIF@0b00@CurrentEL@0b0@SPSel;

  match target_el {
    0b01 => {
      /* Jump to EL1 vector exception handler */
      _PC = VBAR_EL1[63..12] @ vect_offset;
      /* Save PSTATE to SPSR_EL1 */
      SPSR_EL1 = spsr_val;
      /* Transition to EL1 and use SP_EL1 and mask interrupts */
      CurrentEL = 0b01;
    },
    0b10 => {
      /* Jump to EL2 vector exception handler */
      _PC = VBAR_EL2[63..12] @ vect_offset;
      /* Save PSTATE to SPSR_EL2 */
      SPSR_EL2 = spsr_val;
      /* Transition to EL2 and use SP_EL2 and mask interrupts */
      CurrentEL = 0b10;
    },
    _ => fail("Unsupported target exception level")
  };

  SPSel = 0b1;
  DAIF = 0b1111;
}

function handle_fault (addrdesc : AddressDescriptor) -> unit = {
  let fault : FaultRecord = addrdesc.fault;
  let vaddress = addrdesc.vaddress;
  let source_el = fault.access.el;
  let regime = addrdesc.tlbcontext.regime;
  let target_el : bits(2) =
    if fault.secondstage | regime == Regime_EL2 | regime == Regime_EL20 | (source_el == 0b00 & effective_tge())
    then 0b10 else 0b01;

  // Determine Exception Class (EC)
  var ec = 0b000000;
  let il = 0b1;

  if fault.access.acctype == AccessType_IFETCH then {
    ec = if source_el == target_el then 0b100001 else 0b100000;
  } else if fault.access.acctype == AccessType_GPR then {
    ec = if source_el == target_el then 0b100101 else 0b100100;
  } else {
    exit();
  };

  // Determine Fault Status Code (FSC) based on fault type and level
  let level_bit : bits(2) =
    match fault.level {
      0 => 0b00,
      1 => 0b01,
      2 => 0b10,
      3 => 0b11,
      _ => exit(),
    };
  let dfsc : bits(6) =
    if fault.statuscode == Fault_Translation then {
      // Translation faults: 0b0001xx (where xx is level)
      0b0001 @ level_bit
    } else if fault.statuscode == Fault_AccessFlag then {
      // Access flag faults: 0b0010xx (where xx is level)
      0b0010 @ level_bit
    } else if fault.statuscode == Fault_Permission then {
      // Permission faults: 0b0011xx (where xx is level)
      0b0011 @ level_bit
    } else {
      // Default/unknown fault
      0b000000
    };

  // Build ISS (Instruction Specific Syndrome)
  let s1ptw = if fault.s2fs1walk then 0b1 else 0b0;
  let wnr = if fault.write then 0b1 else 0b0;
  let iss = sail_zero_extend(s1ptw @ wnr @ dfsc, 25);
  let esr = sail_zero_extend((ec @ il) @ iss, 64);

  if target_el == 0b10 then {
    ESR_EL2 = esr;
    FAR_EL2 = vaddress;
    if fault.secondstage then {
      HPFAR_EL2 = sail_zero_extend(fault.ipaddress.address[55..12] @ 0x0, 64);
    };
    ELR_EL2 = _PC;
  } else {
    ESR_EL1 = esr;
    FAR_EL1 = vaddress;
    ELR_EL1 = _PC;
  };

  take_exception(target_el, Some(fault))
}

function translate_address(va, access_size, accdesc) = {
  let regime = translation_regime(accdesc.el);

  let s1_enabled = stage1_enabled(regime);
  let s2_enabled = stage2_enabled(regime);

  if not_bool(s1_enabled) & not_bool(s2_enabled) then {
    return Some(truncate(va, addr_size'))
  };

  // Reuse the VTTBR_EL2 read for both VMID and Stage 2 CnP.
  let vttbr = if s2_enabled then VTTBR_EL2 else sail_zeros(64);
  let vmid = vttbr[63..48];
  let s2_cnp = vttbr[0..0];

  let base_tsi : TranslationStartInfo = struct {
    ss = SS_NonSecure,
    regime = regime,
    stage = TranslationStage_S2,
    vmid = vmid,
    asid = 0x0000,
    va = va,
    cnp = s2_cnp,
    accdesc = accdesc,
    size = access_size
  };

  let addrdesc : AddressDescriptor =
    if not_bool(s1_enabled) then {
      translate_s2(base_tsi, s2_cnp, va, access_size, accdesc)
    } else {
      let cnp = slice(get_ttbr(regime, regime_varange(regime, va)), 0, 1);
      let asid = ASID_read(regime);
      let tsi = { base_tsi with stage = TranslationStage_S1, asid = asid, cnp = cnp };
      sail_translation_start(tsi);

      var res : AddressDescriptor =
        if not_bool(s2_enabled) then {
          pgt_walk(tsi, None())
        } else {
          let s1 = pgt_walk(tsi, Some(s2_cnp));
          if is_fault(s1) then s1
          else {
            var s2 = translate_s2(tsi, s2_cnp, sail_zero_extend(s1.paddress.address, 64), access_size, accdesc);
            if not_bool(is_fault(s2)) then {
              s2.tlbcontext.includes_s1_name = true;
              s2.tlbcontext.ia = va;
              s2.tlbcontext.nG = s1.tlbcontext.nG;
            };
            s2
          }
        };

      res.tlbcontext.regime = regime;
      res.tlbcontext.vmid = vmid;
      res.tlbcontext.asid = asid;
      res.tlbcontext.cnp = cnp;
      sail_translation_end(res);
      res
    };

  if is_fault(addrdesc) then {
    handle_fault(addrdesc);
    return None()
  };

  return Some(addrdesc.paddress.address)
}
$else
function translate_address(va, access_size, accdesc) = {
  return Some(va)
}
$endif
