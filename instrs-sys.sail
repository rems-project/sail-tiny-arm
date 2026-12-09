$ifdef SYSTEM_TINY_ARM
/* TLBI */
union clause ast = TLBInvalidation : (TLBIOp, Shareability, TLBILevel, TLBITarget, reg_index)

val decodeTLBI : (bits(3), bits(4), bits(4), bits(3), bits(5)) -> ast
function clause decode (0b1101010100001@(op1:bits(3))@(CRn:bits(4))@(CRm:bits(4))@(op2:bits(3))@(Rt:bits(5))) = {
  decodeTLBI(op1, CRn, CRm, op2, Rt)
}

function decodeTLBI(op1, CRn, CRm, op2, Rt) = {
  let t : reg_index = unsigned(Rt);
  let (tlbi_op, shareability, level, target) : (TLBIOp, Shareability, TLBILevel, TLBITarget) =
    match (op1, CRn, CRm, op2) {
      /* TLBI ALL EL1 (TLBI ALLE1, TLBI ALLE1IS) */
      (0b100, 0b1000, 0b0111, 0b100) => (TLBIOp_ALL, Shareability_NSH, TLBILevel_Any, TLBITarget_ALLE1),
      (0b100, 0b1000, 0b0011, 0b100) => (TLBIOp_ALL, Shareability_ISH, TLBILevel_Any, TLBITarget_ALLE1),
      /* TLBI Stage 1 & 2 by VMID (TLBI VMALLS12E1, TLBI VMALLS12E1IS) */
      (0b100, 0b1000, 0b0111, 0b110) => (TLBIOp_VMALLS12, Shareability_NSH, TLBILevel_Any, TLBITarget_ALLE1),
      (0b100, 0b1000, 0b0011, 0b110) => (TLBIOp_VMALLS12, Shareability_ISH, TLBILevel_Any, TLBITarget_ALLE1),
      /* TLBI Stage 2 by IPA (TLBI IPAS2E1, IPAS2E1IS, IPAS2LE1, IPAS2LE1IS) */
      (0b100, 0b1000, 0b0100, 0b001) => (TLBIOp_IPAS2, Shareability_NSH, TLBILevel_Any, TLBITarget_ALLE1),
      (0b100, 0b1000, 0b0000, 0b001) => (TLBIOp_IPAS2, Shareability_ISH, TLBILevel_Any, TLBITarget_ALLE1),
      (0b100, 0b1000, 0b0100, 0b101) => (TLBIOp_IPAS2, Shareability_NSH, TLBILevel_Last, TLBITarget_ALLE1),
      (0b100, 0b1000, 0b0000, 0b101) => (TLBIOp_IPAS2, Shareability_ISH, TLBILevel_Last, TLBITarget_ALLE1),
      /* TLBI ALL EL2 (TLBI ALLE2, TLBI ALLE2IS) */
      (0b100, 0b1000, 0b0111, 0b000) => (TLBIOp_ALL, Shareability_NSH, TLBILevel_Any, TLBITarget_E2),
      (0b100, 0b1000, 0b0011, 0b000) => (TLBIOp_ALL, Shareability_ISH, TLBILevel_Any, TLBITarget_E2),
      /* TLBI EL2 by VA (TLBI VAE2, TLBI VAE2IS, TLBI VALE2, TLBI VALE2IS) */
      (0b100, 0b1000, 0b0111, 0b001) => (TLBIOp_VA, Shareability_NSH, TLBILevel_Any, TLBITarget_E2),
      (0b100, 0b1000, 0b0011, 0b001) => (TLBIOp_VA, Shareability_ISH, TLBILevel_Any, TLBITarget_E2),
      (0b100, 0b1000, 0b0111, 0b101) => (TLBIOp_VA, Shareability_NSH, TLBILevel_Last, TLBITarget_E2),
      (0b100, 0b1000, 0b0011, 0b101) => (TLBIOp_VA, Shareability_ISH, TLBILevel_Last, TLBITarget_E2),
      /* TLBI by VMID, all ASIDs (TLBI VMALLE1, TLBI VMALLE1IS) */
      (0b000, 0b1000, 0b0111, 0b000) => (TLBIOp_VMALL, Shareability_NSH, TLBILevel_Any, TLBITarget_E1),
      (0b000, 0b1000, 0b0011, 0b000) => (TLBIOp_VMALL, Shareability_ISH, TLBILevel_Any, TLBITarget_E1),
      /* TLBI by VA (TLBI VAE1IS, TLBI VAE1) */
      (0b000, 0b1000, 0b0011, 0b001) => (TLBIOp_VA, Shareability_ISH, TLBILevel_Any, TLBITarget_E1),
      (0b000, 0b1000, 0b0111, 0b001) => (TLBIOp_VA, Shareability_NSH, TLBILevel_Any, TLBITarget_E1),
      /* TLBI by ASID (TLBI ASIDE1IS, TLBI ASIDE1) */
      (0b000, 0b1000, 0b0011, 0b010) => (TLBIOp_ASID, Shareability_ISH, TLBILevel_Any, TLBITarget_E1),
      (0b000, 0b1000, 0b0111, 0b010) => (TLBIOp_ASID, Shareability_NSH, TLBILevel_Any, TLBITarget_E1),
      /* TLBI by VA, all ASIDs (TLBI VAAE1IS, TLBI VAAE1) */
      (0b000, 0b1000, 0b0011, 0b011) => (TLBIOp_VAA, Shareability_ISH, TLBILevel_Any, TLBITarget_E1),
      (0b000, 0b1000, 0b0111, 0b011) => (TLBIOp_VAA, Shareability_NSH, TLBILevel_Any, TLBITarget_E1),
      /* TLBI by VA, last-level only (TLBI VALE1IS, TLBI VALE1) */
      (0b000, 0b1000, 0b0011, 0b101) => (TLBIOp_VA, Shareability_ISH, TLBILevel_Last, TLBITarget_E1),
      (0b000, 0b1000, 0b0111, 0b101) => (TLBIOp_VA, Shareability_NSH, TLBILevel_Last, TLBITarget_E1),
      /* TLBI by VA, all ASIDs, last-level only (TLBI VAALE1IS, TLBI VAALE1) */
      (0b000, 0b1000, 0b0011, 0b111) => (TLBIOp_VAA, Shareability_ISH, TLBILevel_Last, TLBITarget_E1),
      (0b000, 0b1000, 0b0111, 0b111) => (TLBIOp_VAA, Shareability_NSH, TLBILevel_Last, TLBITarget_E1),
      _ => fail("Unsupported TLBI operation encoding")
    };
  TLBInvalidation(tlbi_op, shareability, level, target, t)
}

function decodeASID(v: bits(64)) -> bits(16) = v[63..48]

function decodeVA(v: bits(64)) -> bits(64) =
  sail_zero_extend(v[43..0] @ 0x000, 64)

function decodeIPA(v: bits(64)) -> bits(64) =
  sail_zero_extend(v[43..0] @ 0x000, 64)

function clause execute TLBInvalidation(op, shareability, level, target, t) = {
  _PC = _PC + 4;

  let regime : Regime =
    match target {
      TLBITarget_E1 =>
        if CurrentEL == 0b10 & effective_e2h() & effective_tge() then Regime_EL20 else Regime_EL10,
      TLBITarget_ALLE1 => Regime_EL10,
      TLBITarget_E2 =>
        if effective_e2h() then Regime_EL20 else Regime_EL2
    };

  let s1_vmid : option(bits(16)) =
    if regime == Regime_EL10 & stage2_enabled() then Some(VMID_read()) else None();

  let (addr, asid, vmid) : (option(bits(64)), option(bits(16)), option(bits(16))) =
    match op {
      TLBIOp_ALL => (None(), None(), None()),
      TLBIOp_VMALL => (None(), None(), s1_vmid),
      TLBIOp_VMALLS12 => (None(), None(), Some(VMID_read())),
      TLBIOp_IPAS2 => (Some(decodeIPA(X(t))), None(), Some(VMID_read())),
      TLBIOp_VA => {
        let v = X(t);
        let asid_opt : option(bits(16)) =
          if regime == Regime_EL2 then None() else Some(decodeASID(v));
        (Some(decodeVA(v)), asid_opt, s1_vmid)
      },
      TLBIOp_ASID => (None(), Some(decodeASID(X(t))), s1_vmid),
      TLBIOp_VAA => (Some(decodeVA(X(t))), None(), s1_vmid),
      _ => return ()
    };
  reportTLBI(op, shareability, level, regime, addr, asid, vmid);
}


/* Supervisor Call (SVC) */
union clause ast = SupervisorCall : bits(16)

/* SVC #imm16: 1101 0100 000 imm16 000 01 */
function clause decode (0b11010100000@(imm16:bits(16))@0b00001) = {
  SupervisorCall(imm16)
}

function clause execute SupervisorCall(imm16) = {
  let target_el : bits(2) =
    if CurrentEL == 0b10 | (CurrentEL == 0b00 & effective_tge()) then 0b10 else 0b01;

  /* Build ESR: EC=0b010101 (SVC from AArch64), IL=1, ISS=imm16 */
  let ec : bits(6) = 0b010101;
  let il = 0b1;
  let iss : bits(25) = sail_zero_extend(imm16, 25);
  let esr = sail_zero_extend((ec @ il) @ iss, 64);

  /* Save return address (next instruction after SVC) - must be done before _PC is modified */
  if target_el == 0b10 then {
    ELR_EL2 = _PC + 4;
    ESR_EL2 = esr;
  } else {
    ELR_EL1 = _PC + 4;
    ESR_EL1 = esr;
  };

  take_exception(target_el, None())
}


/* Hypervisor Call (HVC) */
union clause ast = HypervisorCall : bits(16)

/* HVC #imm16: 1101 0100 000 imm16 000 10 */
function clause decode (0b11010100000@(imm16:bits(16))@0b00010) = {
  HypervisorCall(imm16)
}

function clause execute HypervisorCall(imm16) = {
  assert (CurrentEL != 0b00, "Trying to execute HVC from EL0, fault not implemented");

  /* Save return address (next instruction after HVC) - must be done before _PC is modified */
  ELR_EL2 = _PC + 4;

  /* Build ESR_EL2: EC=0b010110 (HVC from AArch64), IL=1, ISS=imm16 */
  let ec : bits(6) = 0b010110;
  let il = 0b1;
  let iss : bits(25) = sail_zero_extend(imm16, 25);
  ESR_EL2 = sail_zero_extend((ec @ il) @ iss, 64);

  take_exception(0b10, None())
}


/* Exception Return (ERET) - EL1 and EL2 */
union clause ast = ExceptionReturn : unit

/* ERET: 1101 0110 1001 1111 0000 0011 1110 0000 */
function clause decode (0b11010110100111110000001111100000) = {
  ExceptionReturn()
}

function clause execute ExceptionReturn() = {
  assert (CurrentEL != 0b00, "Trying to ERET from EL0, fault not implemented");
  let (elr, spsr) : (bits(64), bits(64)) =
    match CurrentEL {
      0b01 => (ELR_EL1, SPSR_EL1),
      0b10 => (ELR_EL2, SPSR_EL2),
      _ => fail("EL3 not supported")
    };

  /* Set PC to the exception link register (no +4 increment) */
  _PC = elr;
  sail_return_exception(());

  /* Check saved program status register */
  assert (spsr[4..4] == 0b0, "AArch32 not supported");
  assert (unsigned(spsr[3..2]) <= unsigned(CurrentEL),
          "Cannot ERET to a higher exception level");
  assert (spsr[3..0] != 0b0001, "Can't have SPSel set to 1 in EL0");

  NZCV = spsr[31..28];
  DAIF = spsr[9..6];
  CurrentEL = spsr[3..2];
  SPSel = spsr[0..0];
}

/* MRS/MSR: Move to/from system registers */
/* is_read: true = MRS (read from system register), false = MSR (write to system register) */
/* The SysRegID is op0 @ op1 @ CRn @ CRm @ op2, taken from the instruction bits:
     sys_reg_id[15..14] = op0 = 0b1 @ instr[19] (o0)
     sys_reg_id[13..11] = op1 = instr[18..16]
     sys_reg_id[10..7]  = CRn = instr[15..12]
     sys_reg_id[6..3]   = CRm = instr[11..8]
     sys_reg_id[2..0]   = op2 = instr[7..5] */
union clause ast = SystemRegisterMove : (/*is_read */bool, SysRegID, reg_index)

val decodeSystemRegisterMove :
    (bool, bits(2), bits(3), bits(4), bits(4), bits(3), bits(5)) -> ast

/* MRS: 1101 0101 0011 op1 CRn CRm op2 Rt (L=1) */
/* MSR: 1101 0101 0001 op1 CRn CRm op2 Rt (L=0) */
function clause decode (0b1101010100@[L]@0b1@[o0]@(op1:bits(3))@(CRn:bits(4))@(CRm:bits(4))@(op2:bits(3))@(Rt:bits(5))) = {
  let op0 : bits(2) = 0b1 @ o0;
  decodeSystemRegisterMove(L == 0b1, op0, op1, CRn, CRm, op2, Rt)
}

function decodeSystemRegisterMove(is_read, op0, op1, CRn, CRm, op2, Rt) = {
  let sys_reg_id = op0 @ op1 @ CRn @ CRm @ op2;
  SystemRegisterMove(is_read, sys_reg_id, unsigned(Rt))
}


val check_sys_reg_el : bits(2) -> unit
function check_sys_reg_el(min_el) =
  assert(unsigned(CurrentEL) >= unsigned(min_el),
         "Trying to access system register from too-low EL, fault not implemented")

/* DAIF is accessible from EL0 when SCTLR_EL1.UMA (bit 9) is set */
val check_daif_access : unit -> unit
function check_daif_access() =
  if CurrentEL == 0b00 then
    assert(SCTLR_EL1[9] == 0b1,
           "Trying to access DAIF from EL0 with SCTLR_EL1.UMA clear, fault not implemented")

val read_sys_reg : SysRegID -> bits(64)
function read_sys_reg(sys_reg_id) = {
  match sys_reg_id {
    0b11@0b000@0b0000@0b0111@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ID_AA64MMFR0_EL1) },
    0b11@0b000@0b0000@0b0111@0b001 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ID_AA64MMFR1_EL1) },
    0b11@0b000@0b0000@0b0111@0b010 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ID_AA64MMFR2_EL1) },
    0b11@0b000@0b0000@0b0111@0b011 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ID_AA64MMFR3_EL1) },
    0b11@0b000@0b0000@0b0111@0b100 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ID_AA64MMFR4_EL1) },
    0b11@0b000@0b0001@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref SCTLR_EL1) },
    0b11@0b000@0b0010@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref TTBR0_EL1) },
    0b11@0b000@0b0010@0b0000@0b001 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref TTBR1_EL1) },
    0b11@0b000@0b0010@0b0000@0b010 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref TCR_EL1) },
    0b11@0b000@0b0100@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref SPSR_EL1) },
    0b11@0b000@0b0100@0b0000@0b001 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ELR_EL1) },
    0b11@0b000@0b0100@0b0010@0b010 => { check_sys_reg_el(0b01); sail_zero_extend(CurrentEL @ 0b00, 64) },
    0b11@0b000@0b0101@0b0010@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref ESR_EL1) },
    0b11@0b000@0b0110@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref FAR_EL1) },
    0b11@0b000@0b0111@0b0100@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref PAR_EL1) },
    0b11@0b000@0b1100@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_read(sys_reg_id, ref VBAR_EL1) },
    0b11@0b011@0b0100@0b0010@0b000 => { check_sys_reg_el(0b00); sail_zero_extend(NZCV @ 0x0000000, 64) },
    0b11@0b011@0b0100@0b0010@0b001 => { check_daif_access(); sail_zero_extend(DAIF @ 0b000000, 64) },
    /* EL2 system registers (op1 = 0b100) */
    0b11@0b100@0b0001@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref SCTLR_EL2) },
    0b11@0b100@0b0001@0b0001@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref HCR_EL2) },
    0b11@0b100@0b0010@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref TTBR0_EL2) },
    0b11@0b100@0b0010@0b0000@0b001 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref TTBR1_EL2) },
    0b11@0b100@0b0010@0b0000@0b010 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref TCR_EL2) },
    0b11@0b100@0b0010@0b0001@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref VTTBR_EL2) },
    0b11@0b100@0b0010@0b0001@0b010 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref VTCR_EL2) },
    0b11@0b100@0b0100@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref SPSR_EL2) },
    0b11@0b100@0b0100@0b0000@0b001 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref ELR_EL2) },
    0b11@0b100@0b0101@0b0010@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref ESR_EL2) },
    0b11@0b100@0b0110@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref FAR_EL2) },
    0b11@0b100@0b0110@0b0000@0b100 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref HPFAR_EL2) },
    0b11@0b100@0b1100@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_read(sys_reg_id, ref VBAR_EL2) },
    _ => fail("Unsupported System Register")
  }
}

val write_sys_reg : (SysRegID, bits(64)) -> unit
function write_sys_reg(sys_reg_id, value) = {
  match sys_reg_id {
    0b11@0b000@0b0000@0b0111@0b000 => { check_sys_reg_el(0b01); fail("ID_AA64MMFR0_EL1 is not writable") },
    0b11@0b000@0b0000@0b0111@0b001 => { check_sys_reg_el(0b01); fail("ID_AA64MMFR1_EL1 is not writable") },
    0b11@0b000@0b0000@0b0111@0b010 => { check_sys_reg_el(0b01); fail("ID_AA64MMFR2_EL1 is not writable") },
    0b11@0b000@0b0000@0b0111@0b011 => { check_sys_reg_el(0b01); fail("ID_AA64MMFR3_EL1 is not writable") },
    0b11@0b000@0b0000@0b0111@0b100 => { check_sys_reg_el(0b01); fail("ID_AA64MMFR4_EL1 is not writable") },
    0b11@0b000@0b0001@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref SCTLR_EL1, value) },
    0b11@0b000@0b0010@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref TTBR0_EL1, value) },
    0b11@0b000@0b0010@0b0000@0b001 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref TTBR1_EL1, value) },
    0b11@0b000@0b0010@0b0000@0b010 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref TCR_EL1, value) },
    0b11@0b000@0b0100@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref SPSR_EL1, value) },
    0b11@0b000@0b0100@0b0000@0b001 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref ELR_EL1, value) },
    0b11@0b000@0b0100@0b0010@0b010 => { check_sys_reg_el(0b01); fail("CurrentEL is not writable") },
    0b11@0b000@0b0101@0b0010@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref ESR_EL1, value) },
    0b11@0b000@0b0110@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref FAR_EL1, value) },
    0b11@0b000@0b0111@0b0100@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref PAR_EL1, value) },
    0b11@0b000@0b1100@0b0000@0b000 => { check_sys_reg_el(0b01); sail_sys_reg_write(sys_reg_id, ref VBAR_EL1, value) },
    0b11@0b011@0b0100@0b0010@0b000 => { check_sys_reg_el(0b00); NZCV = value[31..28] },
    0b11@0b011@0b0100@0b0010@0b001 => { check_daif_access(); DAIF = value[9..6] },
    /* EL2 system registers (op1 = 0b100) */
    0b11@0b100@0b0001@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref SCTLR_EL2, value) },
    0b11@0b100@0b0001@0b0001@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref HCR_EL2, value) },
    0b11@0b100@0b0010@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref TTBR0_EL2, value) },
    0b11@0b100@0b0010@0b0000@0b001 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref TTBR1_EL2, value) },
    0b11@0b100@0b0010@0b0000@0b010 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref TCR_EL2, value) },
    0b11@0b100@0b0010@0b0001@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref VTTBR_EL2, value) },
    0b11@0b100@0b0010@0b0001@0b010 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref VTCR_EL2, value) },
    0b11@0b100@0b0100@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref SPSR_EL2, value) },
    0b11@0b100@0b0100@0b0000@0b001 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref ELR_EL2, value) },
    0b11@0b100@0b0101@0b0010@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref ESR_EL2, value) },
    0b11@0b100@0b0110@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref FAR_EL2, value) },
    0b11@0b100@0b0110@0b0000@0b100 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref HPFAR_EL2, value) },
    0b11@0b100@0b1100@0b0000@0b000 => { check_sys_reg_el(0b10); sail_sys_reg_write(sys_reg_id, ref VBAR_EL2, value) },
    _ => fail("Unsupported System Register")
  }
}


function clause execute SystemRegisterMove(is_read, sys_reg_id, t) = {
  _PC = _PC + 4;

  if is_read then X(t) = read_sys_reg(sys_reg_id)
  else write_sys_reg(sys_reg_id, X(t))
}


/* MSR (immediate): MSR <pstatefield>, #imm */
/* Covers the whole op0 = 0b00, CRn = 0b0100 class; the field is selected by (op1, op2)
   and the immediate is CRm.*/
union clause ast = SysRegImm : (/* op1 */ bits(3), /* CRm */ bits(4), /* op2 */ bits(3))

/* MSR (immediate): 1101 0101 0000 0 op1 0100 CRm op2 11111 */
function clause decode (0b1101010100000@(op1:bits(3))@0b0100@(CRm:bits(4))@(op2:bits(3))@0b11111) = {
  SysRegImm(op1, CRm, op2)
}

function clause execute SysRegImm(op1, imm, op2) = {
  _PC = _PC + 4;

  match (op1, op2) {
    /* SPSel */
    (0b000, 0b101) => { check_sys_reg_el(0b01); SPSel = imm[0] },
    /* DAIFSet */
    (0b011, 0b110) => { check_daif_access(); DAIF = DAIF | imm },
    /* DAIFClr */
    (0b011, 0b111) => { check_daif_access(); DAIF = DAIF & not_vec(imm) },
    _ => fail("Unknown register for immediate write")
  }
}
$endif
