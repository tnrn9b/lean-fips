/-
  Spec/AESSbox.lean — the S-box and the inverse S-box undo each other
  (FIPS 197 §5.3.2), over all 256 bytes.

  Each claim is a finite check: the kernel evaluates the 256 cases of
  `(List.range 256).all …` (the `∀ b < 256` form has no computable
  `Decidable` instance in core), and the statement for a free byte follows
  by reading that check at `b.toNat`.
-/

import GoFips140Lean.Spec.AES

namespace Go.Spec.AES

#guard (List.range 256).all fun i => invSbox (sbox i.toUInt8) == i.toUInt8
#guard (List.range 256).all fun i => sbox (invSbox i.toUInt8) == i.toUInt8

theorem invSbox_sbox_all :
    ((List.range 256).all fun i => invSbox (sbox i.toUInt8) == i.toUInt8) = true := by
  decide +kernel

theorem sbox_invSbox_all :
    ((List.range 256).all fun i => sbox (invSbox i.toUInt8) == i.toUInt8) = true := by
  decide +kernel

/-- Every byte is `Nat.toUInt8` of its value, which is below 256. -/
theorem byte_mem_range256 (b : UInt8) :
    b.toNat ∈ List.range 256 ∧ b.toNat.toUInt8 = b := by
  refine ⟨List.mem_range.mpr ?_, ?_⟩
  · have := b.toNat_lt
    omega
  · simp

/-- The inverse S-box undoes the S-box (§5.3.2). -/
theorem invSbox_sbox (b : UInt8) : invSbox (sbox b) = b := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 b
  have h := List.all_eq_true.mp invSbox_sbox_all _ hm
  rw [hb] at h
  exact beq_iff_eq.mp h

/-- The S-box undoes the inverse S-box. -/
theorem sbox_invSbox (b : UInt8) : sbox (invSbox b) = b := by
  obtain ⟨hm, hb⟩ := byte_mem_range256 b
  have h := List.all_eq_true.mp sbox_invSbox_all _ hm
  rw [hb] at h
  exact beq_iff_eq.mp h

end Go.Spec.AES
