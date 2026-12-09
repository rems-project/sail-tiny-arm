$ifdef SYSTEM_TINY_ARM
struct Permissions = {
  allow_write : bool,
  allow_unprivileged_data : bool,
  allow_unprivileged_exec : bool, // also just "allow_exec" in single EL translation regimes
  allow_privileged_exec : bool,
}

function extract_perms_table(descriptor : bits(64)) -> Permissions = {
  let ap_table = descriptor[62..61];

  return struct {
    allow_write = ap_table[1] == 0b0,
    allow_unprivileged_data = ap_table[0] == 0b0,
    allow_unprivileged_exec = descriptor[60] == 0b0,
    allow_privileged_exec = descriptor[59] == 0b0,
  }
}

function extract_perms_leaf(descriptor : bits(64)) -> Permissions = {
  let ap = descriptor[7..6];

  return struct {
    allow_write = ap[1] == 0b0,
    allow_unprivileged_data = ap[0] == 0b1,
    allow_unprivileged_exec = descriptor[54] == 0b0,
    allow_privileged_exec = descriptor[53] == 0b0,
  }
}

struct S2Permissions = {
  allow_read : bool,
  allow_write : bool,
  allow_unprivileged_exec : bool,
  allow_privileged_exec : bool,
}

function extract_s2_perms_leaf(descriptor : bits(64)) -> S2Permissions = {
  let s2ap = descriptor[7..6];
  let (allow_px, allow_ux) : (bool, bool) =
    match descriptor[54..53] {
      0b00 => (true, true),
      0b01 => (false, true),
      0b10 => (false, false),
      0b11 => (true, false),
    };

  return struct {
    allow_read = s2ap[0] == 0b1,
    allow_write = s2ap[1] == 0b1,
    allow_unprivileged_exec = allow_ux,
    allow_privileged_exec = allow_px,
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

function create_AccessDescriptorS2TTW (accdesc_in : AccessDescriptor) -> AccessDescriptor = {
  var accdesc : AccessDescriptor = base_AccessDescriptor(AccessType_TTW);
  accdesc.el = accdesc_in.el;
  accdesc.ss = accdesc_in.ss;
  accdesc.read = true;
  return(accdesc)
}

function effective_e2h () -> bool = {
  HCR_EL2[34] == 0b1
}

function effective_tge () -> bool = {
  HCR_EL2[27] == 0b1
}

function translation_regime (el : bits(2)) -> Regime = {
  match el {
    0b10 => if effective_e2h() then Regime_EL20 else Regime_EL2,
    0b00 => if effective_e2h() & effective_tge() then Regime_EL20 else Regime_EL10,
    0b01 => Regime_EL10,
    0b11 => fail("EL3 not supported")
  }
}

function stage1_enabled (regime : Regime, el : bits(2)) -> bool = {
  match regime {
    Regime_EL10 => not_bool(el == 0b00 & effective_tge() & not_bool(effective_e2h())) & (SCTLR_EL1[0] == 0b1),
    Regime_EL20 => SCTLR_EL2[0] == 0b1,
    Regime_EL2 => SCTLR_EL2[0] == 0b1,
    _ => fail("Unsupported translation regime")
  }
}

function stage2_enabled () -> bool = {
  HCR_EL2[0] == 0b1 & not_bool(effective_tge())
}

function get_VARange (va : bits(64)) -> VARange = {
  if va[48] == 0b0 then {
    VARange_LOWER
  } else {
    VARange_UPPER
  }
}

function regime_varange (regime : Regime, va : bits(64)) -> VARange = {
  match regime {
    Regime_EL2 => VARange_LOWER,
    Regime_EL10 => get_VARange(va),
    Regime_EL20 => get_VARange(va),
    _ => fail("Unsupported translation regime")
  }
}

function va_out_of_range (regime : Regime, va : bits(64)) -> bool = {
  match regime {
    Regime_EL2 => va[63..48] != 0x0000,
    Regime_EL10 => not_bool(va[63..48] == 0x0000 | va[63..48] == 0xFFFF),
    Regime_EL20 => not_bool(va[63..48] == 0x0000 | va[63..48] == 0xFFFF),
    _ => fail("Unsupported translation regime")
  }
}

function ipa_out_of_range (ipa : bits(56)) -> bool = {
  ipa[55..48] != 0x00
}

function get_ttbr (regime : Regime, varange : VARange) -> bits(64) = {
  match (regime, varange) {
    (Regime_EL10, VARange_LOWER) => TTBR0_EL1,
    (Regime_EL10, VARange_UPPER) => TTBR1_EL1,
    (Regime_EL20, VARange_LOWER) => TTBR0_EL2,
    (Regime_EL20, VARange_UPPER) => TTBR1_EL2,
    (Regime_EL2, _) => TTBR0_EL2,
    _ => fail("Unsupported translation regime")
  }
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

function ASID_read (regime : Regime) -> bits(16) = {
  match regime {
    Regime_EL10 =>
      if slice(TCR_EL1, 22, 1) == 0b0 then
        slice(TTBR0_EL1, 48, 16)
      else
        slice(TTBR1_EL1, 48, 16),
    Regime_EL20 =>
      if slice(TCR_EL2, 22, 1) == 0b0 then
        slice(TTBR0_EL2, 48, 16)
      else
        slice(TTBR1_EL2, 48, 16),
    Regime_EL2 => 0x0000,
    _ => fail("Unsupported translation regime")
  }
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
  match regime {
    Regime_EL2 => {
      if accdesc.acctype == AccessType_IFETCH then {
        return perms.allow_unprivileged_exec;
      };

      if accdesc.write & not_bool(perms.allow_write) then {
        return false;
      };

      return true;
    },
    _ => {
      let at_el0 = accdesc.el == 0b00;

      if accdesc.acctype == AccessType_IFETCH then {
        if at_el0 then {
          return perms.allow_unprivileged_exec;
        } else {
          return perms.allow_privileged_exec;
        }
      };

      if accdesc.write & not_bool(perms.allow_write) then {
        return false;
      };

      if at_el0 & not_bool(perms.allow_unprivileged_data) then {
        return false;
      };

      return true;
    }
  }
}

/* If it returns true, the Stage 2 access is allowed */
function check_s2_permission (
  perms : S2Permissions,
  accdesc : AccessDescriptor
) -> bool = {
  if accdesc.acctype == AccessType_IFETCH then {
    let at_el0 = accdesc.el == 0b00;
    if at_el0 then {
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
  ipa : bits(56),
  va : bits(64),
  s2_accdesc : AccessDescriptor,
  orig_accdesc : AccessDescriptor
) -> AddressDescriptor = {
  // Address descriptor to be returned from the Stage 2 page table walk.
  // Fault metadata (access, write) comes from the originating access, while
  // Stage 2 permission checks use s2_accdesc (which is AccessType_TTW on s2fs1walk).
  var addrdesc = base_AddressDescriptor(orig_accdesc);
  addrdesc.vaddress = va;
  addrdesc.fault.write = orig_accdesc.write;
  addrdesc.fault.access = orig_accdesc;
  addrdesc.fault.secondstage = true;
  addrdesc.fault.s2fs1walk = s2_accdesc.acctype == AccessType_TTW;
  addrdesc.fault.ipaddress.address = ipa;

  if ipa_out_of_range(ipa) then {
    addrdesc.fault.statuscode = Fault_Translation;
    addrdesc.fault.level = 0;
    return addrdesc
  };

  let baseaddress = get_s2_translation_base_address();
  let ipa_64 = sail_zero_extend(ipa, 64);
  var descaddress = get_TTEntryAddress(0, ipa_64, baseaddress);

  foreach (level from 0 to 3) {
    addrdesc.fault.level = level;

    let walkaccess = create_AccessDescriptorS2TTW(s2_accdesc);
    let descriptor = read_memory(8, descaddress, walkaccess);

    match decode_desc_type(descriptor, level) {
      DescriptorType_Table => {
        // Stage 2 table descriptors do not carry hierarchical permission bits.
        let next_baseaddress = 0x00 @ descriptor[47..12] @ 0x000;
        assert (level < 3, "Table entry at level 3");
        descaddress = get_TTEntryAddress(level + 1, ipa_64, next_baseaddress);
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
        if not_bool(check_s2_permission(perms, s2_accdesc)) then {
          addrdesc.fault.statuscode = Fault_Permission;
          if s2_accdesc.acctype == AccessType_GPR & s2_accdesc.read & not_bool(perms.allow_read) then {
            addrdesc.fault.write = false;
          };
          return addrdesc
        };

        let offset = 12 + (3 - level) * 9;
        let out_pa = 0x00 @ descriptor[47..offset] @ ipa[offset - 1 .. 0];
        addrdesc.fault = base_FaultRecord(orig_accdesc);
        addrdesc.paddress.address = out_pa;
        addrdesc.tlbcontext.includes_s2_name = true;
        addrdesc.tlbcontext.ia = ipa_64;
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

function pgt_walk(regime : Regime, va : bits(64), accdesc : AccessDescriptor, s2_enabled : bool) -> AddressDescriptor = {
  let varange = regime_varange(regime, va);

  let baseaddress = get_translation_base_address(regime, varange);
  var descaddress = get_TTEntryAddress(0, va, baseaddress);

  // Address descriptor to be returned from the page table walk
  var addrdesc = base_AddressDescriptor(accdesc);
  addrdesc.vaddress = va;
  addrdesc.fault.write = accdesc.write;
  addrdesc.fault.access = accdesc;

  foreach (level from 0 to 3) {
    addrdesc.fault.level = level;

    let walkaccess = create_AccessDescriptorTTW(level == 0, varange);
    let desc_pa : bits(56) =
      if s2_enabled then {
        let s2_walkdesc = s2_pgt_walk(descaddress, va, walkaccess, accdesc);
        if is_fault(s2_walkdesc) then {
          return s2_walkdesc
        };
        s2_walkdesc.paddress.address
      } else {
        descaddress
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
        addrdesc.tlbcontext.nG = match regime {
          Regime_EL2 => 0b0,
          _ => descriptor[11..11]
        };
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
    if fault.secondstage | regime == Regime_EL2 | regime == Regime_EL20 | (source_el == 0b00 & effective_tge()) then {
      0b10
    } else {
      0b01
    };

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
  let s1_enabled = stage1_enabled(regime, accdesc.el);
  let s2_enabled = (regime == Regime_EL10) & stage2_enabled();

  // If both Stage 1 and Stage 2 are disabled for this regime, bypass translation.
  if not_bool(s1_enabled) & not_bool(s2_enabled) then {
    return Some(truncate(va, addr_size'))
  };

  // Announce translation start
  let cnp =
    if s1_enabled then {
      let varange = regime_varange(regime, va);
      slice(get_ttbr(regime, varange), 0, 1)
    } else {
      slice(VTTBR_EL2, 0, 1)
    };

  let asid = if s1_enabled then ASID_read(regime) else 0x0000;
  let vmid = if s2_enabled then VMID_read() else 0x0000;

  let tsi : TranslationStartInfo = struct {
    ss = SS_NonSecure,
    regime = regime,
    vmid = vmid,
    asid = asid,
    va = va,
    cnp = cnp,
    accdesc = accdesc,
    size = access_size
  };
  sail_translation_start(tsi);

  var addrdesc =
    if s1_enabled then {
      if va_out_of_range(regime, va) then {
        var ad = base_AddressDescriptor(accdesc);
        ad.vaddress = va;
        ad.fault.statuscode = Fault_Translation;
        ad.fault.write = accdesc.write;
        ad.fault.access = accdesc;
        ad
      } else {
        let s1_addrdesc = pgt_walk(regime, va, accdesc, s2_enabled);
        if is_fault(s1_addrdesc) | not_bool(s2_enabled) then {
          s1_addrdesc
        } else {
          var s2_addrdesc = s2_pgt_walk(s1_addrdesc.paddress.address, va, accdesc, accdesc);
          if not_bool(is_fault(s2_addrdesc)) then {
            s2_addrdesc.tlbcontext.includes_s1_name = true;
            s2_addrdesc.tlbcontext.ia = va;
            s2_addrdesc.tlbcontext.nG = s1_addrdesc.tlbcontext.nG;
          };
          s2_addrdesc
        }
      }
    } else {
      // Stage 1 disabled, Stage 2 enabled (Regime_EL10): treat VA directly as IPA
      if va[63..48] != 0x0000 then {
        var ad = base_AddressDescriptor(accdesc);
        ad.vaddress = va;
        ad.fault.statuscode = Fault_Translation;
        ad.fault.write = accdesc.write;
        ad.fault.access = accdesc;
        ad.fault.secondstage = true;
        ad.fault.s2fs1walk = false;
        ad.fault.ipaddress.address = truncate(va, 56);
        ad.fault.level = 0;
        ad
      } else {
        s2_pgt_walk(truncate(va, 56), va, accdesc, accdesc)
      }
    };

  addrdesc.tlbcontext.regime = regime;
  addrdesc.tlbcontext.vmid = vmid;
  addrdesc.tlbcontext.asid = asid;
  addrdesc.tlbcontext.cnp = cnp;

  // Announce result
  sail_translation_end(addrdesc);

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
