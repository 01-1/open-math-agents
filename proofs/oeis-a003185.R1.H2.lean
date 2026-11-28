import OMAReductions.R_oeis_a003185_R1

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace Gamma0Index96

/-!
Left cosets are distinguished by the projective direction of the first
column modulo 96. The representatives are ordered by the 48 directions modulo
32 and the 4 directions modulo 3. Each listed matrix has determinant one.
-/

private structure Entries where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def representatives : Array Entries :=
  #[⟨1, 0, 0, 1⟩, ⟨1, 0, -32, 1⟩, ⟨1, 0, 32, 1⟩,
    ⟨33, -1, -32, 1⟩, ⟨1, 0, 33, 1⟩, ⟨1, -1, 1, 0⟩,
    ⟨1, 0, -31, 1⟩, ⟨33, -1, 1, 0⟩, ⟨1, 0, -30, 1⟩,
    ⟨1, 0, 34, 1⟩, ⟨1, 0, 2, 1⟩, ⟨33, -1, 34, -1⟩,
    ⟨1, 0, 3, 1⟩, ⟨1, 0, -29, 1⟩, ⟨1, 0, 35, 1⟩,
    ⟨33, 8, -29, -7⟩, ⟨1, 0, 36, 1⟩, ⟨1, 0, 4, 1⟩,
    ⟨1, 0, -28, 1⟩, ⟨33, 8, 4, 1⟩, ⟨1, 0, -27, 1⟩,
    ⟨1, 0, 37, 1⟩, ⟨1, 0, 5, 1⟩, ⟨33, 8, 37, 9⟩,
    ⟨1, 0, 6, 1⟩, ⟨1, 0, -26, 1⟩, ⟨1, 0, 38, 1⟩,
    ⟨33, 14, -26, -11⟩, ⟨1, 0, 39, 1⟩, ⟨1, 0, 7, 1⟩,
    ⟨1, 0, -25, 1⟩, ⟨33, 14, 7, 3⟩, ⟨1, 0, -24, 1⟩,
    ⟨1, 0, 40, 1⟩, ⟨1, 0, 8, 1⟩, ⟨33, 14, 40, 17⟩,
    ⟨1, 0, 9, 1⟩, ⟨1, 0, -23, 1⟩, ⟨1, 0, 41, 1⟩,
    ⟨33, -10, -23, 7⟩, ⟨1, 0, 42, 1⟩, ⟨1, 0, 10, 1⟩,
    ⟨1, 0, -22, 1⟩, ⟨33, -10, 10, -3⟩, ⟨1, 0, -21, 1⟩,
    ⟨1, 0, 43, 1⟩, ⟨1, 0, 11, 1⟩, ⟨33, -10, 43, -13⟩,
    ⟨1, 0, 12, 1⟩, ⟨1, 0, -20, 1⟩, ⟨1, 0, 44, 1⟩,
    ⟨33, 5, -20, -3⟩, ⟨1, 0, 45, 1⟩, ⟨1, 0, 13, 1⟩,
    ⟨1, 0, -19, 1⟩, ⟨33, 5, 13, 2⟩, ⟨1, 0, -18, 1⟩,
    ⟨1, 0, 46, 1⟩, ⟨1, 0, 14, 1⟩, ⟨33, 5, 46, 7⟩,
    ⟨1, 0, 15, 1⟩, ⟨1, 0, -17, 1⟩, ⟨1, 0, 47, 1⟩,
    ⟨33, 2, -17, -1⟩, ⟨1, 0, -48, 1⟩, ⟨1, 0, 16, 1⟩,
    ⟨1, 0, -16, 1⟩, ⟨33, 2, 16, 1⟩, ⟨1, 0, -15, 1⟩,
    ⟨1, 0, -47, 1⟩, ⟨1, 0, 17, 1⟩, ⟨33, -7, -47, 10⟩,
    ⟨1, 0, 18, 1⟩, ⟨1, 0, -14, 1⟩, ⟨1, 0, -46, 1⟩,
    ⟨33, -7, -14, 3⟩, ⟨1, 0, -45, 1⟩, ⟨1, 0, 19, 1⟩,
    ⟨1, 0, -13, 1⟩, ⟨33, -7, 19, -4⟩, ⟨1, 0, -12, 1⟩,
    ⟨1, 0, -44, 1⟩, ⟨1, 0, 20, 1⟩, ⟨33, -7, 52, -11⟩,
    ⟨1, 0, 21, 1⟩, ⟨1, 0, -11, 1⟩, ⟨1, 0, -43, 1⟩,
    ⟨-63, 23, -11, 4⟩, ⟨1, 0, -42, 1⟩, ⟨1, 0, 22, 1⟩,
    ⟨1, 0, -10, 1⟩, ⟨-63, 20, 22, -7⟩, ⟨1, 0, -9, 1⟩,
    ⟨1, 0, -41, 1⟩, ⟨1, 0, 23, 1⟩, ⟨33, -4, -41, 5⟩,
    ⟨1, 0, 24, 1⟩, ⟨1, 0, -8, 1⟩, ⟨1, 0, -40, 1⟩,
    ⟨33, -4, -8, 1⟩, ⟨1, 0, -39, 1⟩, ⟨1, 0, 25, 1⟩,
    ⟨1, 0, -7, 1⟩, ⟨33, -4, 25, -3⟩, ⟨1, 0, -6, 1⟩,
    ⟨1, 0, -38, 1⟩, ⟨1, 0, 26, 1⟩, ⟨33, -13, -38, 15⟩,
    ⟨1, 0, 27, 1⟩, ⟨1, 0, -5, 1⟩, ⟨1, 0, -37, 1⟩,
    ⟨33, -13, -5, 2⟩, ⟨1, 0, -36, 1⟩, ⟨1, 0, 28, 1⟩,
    ⟨1, 0, -4, 1⟩, ⟨33, -13, 28, -11⟩, ⟨1, 0, -3, 1⟩,
    ⟨1, 0, -35, 1⟩, ⟨1, 0, 29, 1⟩, ⟨33, -16, -35, 17⟩,
    ⟨1, 0, 30, 1⟩, ⟨1, 1, -2, -1⟩, ⟨1, 0, -34, 1⟩,
    ⟨33, 17, -2, -1⟩, ⟨1, 0, -33, 1⟩, ⟨1, 0, 31, 1⟩,
    ⟨1, 1, -1, 0⟩, ⟨33, -16, 31, -15⟩, ⟨-32, -1, 33, 1⟩,
    ⟨-32, -1, 1, 0⟩, ⟨-32, -1, -31, -1⟩, ⟨0, -1, 1, 0⟩,
    ⟨34, 1, 33, 1⟩, ⟨34, -1, 1, 0⟩, ⟨34, 11, -31, -10⟩,
    ⟨-30, -1, 1, 0⟩, ⟨4, -1, 33, -8⟩, ⟨4, -1, 1, 0⟩,
    ⟨4, -1, -31, 8⟩, ⟨36, -1, 1, 0⟩, ⟨-26, 11, 33, -14⟩,
    ⟨-26, -1, 1, 0⟩, ⟨-26, -5, -31, -6⟩, ⟨6, -1, 1, 0⟩,
    ⟨40, -17, 33, -14⟩, ⟨40, -1, 1, 0⟩, ⟨40, -9, -31, 7⟩,
    ⟨-24, -1, 1, 0⟩, ⟨10, 3, 33, 10⟩, ⟨10, -1, 1, 0⟩,
    ⟨10, 1, -31, -3⟩, ⟨42, -1, 1, 0⟩, ⟨-20, 3, 33, -5⟩,
    ⟨-20, -1, 1, 0⟩, ⟨-20, -9, -31, -14⟩, ⟨12, -1, 1, 0⟩,
    ⟨46, -7, 33, -5⟩, ⟨46, -1, 1, 0⟩, ⟨46, 3, -31, -2⟩,
    ⟨-18, -1, 1, 0⟩, ⟨16, -1, 33, -2⟩, ⟨16, -1, 1, 0⟩,
    ⟨16, -1, -31, 2⟩, ⟨-48, -1, 1, 0⟩, ⟨-14, -3, 33, 7⟩,
    ⟨-14, -1, 1, 0⟩, ⟨-14, 5, -31, 11⟩, ⟨18, -1, 1, 0⟩,
    ⟨52, 11, 33, 7⟩, ⟨-44, -1, 1, 0⟩, ⟨-44, -17, -31, -12⟩,
    ⟨-12, -1, 1, 0⟩, ⟨22, 7, -63, -20⟩, ⟨22, -1, 1, 0⟩,
    ⟨22, 5, -31, -7⟩, ⟨-42, -1, 1, 0⟩, ⟨-8, -1, 33, 4⟩,
    ⟨-8, -1, 1, 0⟩, ⟨-8, -1, -31, -4⟩, ⟨24, -1, 1, 0⟩,
    ⟨-38, -15, 33, 13⟩, ⟨-38, -1, 1, 0⟩, ⟨-38, -11, -31, -9⟩,
    ⟨-6, -1, 1, 0⟩, ⟨28, 11, 33, 13⟩, ⟨28, -1, 1, 0⟩,
    ⟨28, -9, -31, 10⟩, ⟨-36, -1, 1, 0⟩, ⟨-2, -1, 33, 16⟩,
    ⟨-2, -1, 1, 0⟩, ⟨-2, 1, -31, 15⟩, ⟨30, -1, 1, 0⟩]

private def entries (i : Fin 192) : Entries := representatives.getD i.val ⟨1, 0, 0, 1⟩

private def cross (a c : ℤ) (i : Fin 192) : ZMod 96 :=
  (a : ZMod 96) * ((entries i).c : ZMod 96) - (c : ZMod 96) * ((entries i).a : ZMod 96)

private theorem entries_det : ∀ i : Fin 192, (entries i).a * (entries i).d -
    (entries i).b * (entries i).c = 1 := by
  decide +kernel

private def representative (i : Fin 192) : SL(2, ℤ) :=
  ⟨!![(entries i).a, (entries i).b; (entries i).c, (entries i).d], by
    simpa [Matrix.det_fin_two] using entries_det i⟩

private def chart (m p j : ℕ) : ℕ × ℕ :=
  if j < m then (1, j) else (p * (j - m), 1)

/-- The first direction with vanishing cross product modulo the local modulus. -/
private def localIndex (m p a c : ℕ) : ℕ :=
  ((List.range (m + m / p)).find? fun j =>
    let (u, v) := chart m p j
    (a * v) % m == (c * u) % m).getD 0

private def representativeIndex (a c : Fin 96) : Fin 192 :=
  ⟨(4 * localIndex 32 2 a.val c.val + localIndex 3 3 a.val c.val) % 192, by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covers : ∀ a c : Fin 96,
    cross (a.val : ℤ) (c.val : ℤ) (representativeIndex a c) = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem distinct : ∀ i j : Fin 192,
    cross (entries i).a (entries i).c j = 0 → i = j := by
  decide +kernel

private lemma coset_eq (g h : SL(2, ℤ)) :
    (QuotientGroup.mk g : SL(2, ℤ) ⧸ Gamma0 96) = QuotientGroup.mk h ↔
      (g 0 0 : ZMod 96) * (h 1 0 : ZMod 96) - (g 1 0 : ZMod 96) * (h 0 0 : ZMod 96) = 0 := by
  rw [QuotientGroup.eq, Gamma0_mem]
  change ((((g⁻¹).1 * h.1) 1 0 : ℤ) : ZMod 96) = 0 ↔ _
  rw [(Matrix.two_mul_expl (g⁻¹).1 h.1).2.2.1, SL2_inv_expl]
  change (((-(g 1 0) * h 0 0 + g 0 0 * h 1 0 : ℤ) : ZMod 96) = 0) ↔ _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, neg_mul, sub_eq_add_neg, add_comm]

private def residue (x : ℤ) : Fin 96 := ⟨(x : ZMod 96).val, ZMod.val_lt _⟩

private theorem cast_residue (x : ℤ) : ((residue x).val : ZMod 96) = (x : ZMod 96) := by
  exact ZMod.natCast_zmod_val (x : ZMod 96)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem index : (Gamma0 96).index = 192 := by
  let toCoset (i : Fin 192) : SL(2, ℤ) ⧸ Gamma0 96 := QuotientGroup.mk (representative i)
  have hinj : Function.Injective toCoset := by
    intro i j hij
    apply distinct i j
    exact (coset_eq (representative i) (representative j)).mp hij
  have hsurj : Function.Surjective toCoset := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let a := residue (g 0 0)
    let c := residue (g 1 0)
    refine ⟨representativeIndex a c, ?_⟩
    symm
    apply (coset_eq g (representative (representativeIndex a c))).mpr
    have hcover := covers a c
    simpa [cross, a, c, cast_residue, representative] using hcover
  rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective toCoset ⟨hinj, hsurj⟩)]
  simp

end Gamma0Index96

theorem OMA.solution : OMA.R_oeis_a003185_R1.H2 := Gamma0Index96.index
