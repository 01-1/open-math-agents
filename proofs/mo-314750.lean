import OMAStatements.S_mo_314750
import Mathlib
open Matrix OMA.S_mo_314750
private def blk {I : Type} [DecidableEq I] [Fintype I] (U : SU I) : Matrix (I ⊕ I) (I ⊕ I) ℂ := fromBlocks U.val 0 0 1
private theorem blk_mem {I : Type} [DecidableEq I] [Fintype I] (U : SU I) : blk U ∈ SU (I ⊕ I) := by
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp U.property
  rw [mem_unitaryGroup_iff] at hu
  apply mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply mem_unitaryGroup_iff.mpr
    change blk U * (blk U).conjTranspose = 1
    change U.val * U.val.conjTranspose = 1 at hu
    simp [blk,fromBlocks_conjTranspose,fromBlocks_multiply,hu,fromBlocks_one]
  · simp [blk,hd]
private def emb (n : ℕ) : SU (Reg n) →* SU (Reg (n+1)) where
  toFun U := ⟨blk U, blk_mem U⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' U V := by apply Subtype.ext; change fromBlocks (U.val * V.val) 0 0 1 = blk U * blk V; simp [blk,fromBlocks_multiply]
private def lo : (n : ℕ) → Reg n | 0 => (0 : Q) | n+1 => Sum.inl (lo n)
private def hi : (n : ℕ) → Reg n | 0 => (1 : Q) | n+1 => Sum.inr (hi n)
private theorem diag (A : SU Q) : A.val 0 0 = star (A.val 1 1) := by
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp A.property
  rw [mem_unitaryGroup_iff] at hu
  have h := congrArg (fun M : Matrix Q Q ℂ => A.val.adjugate * M) hu
  rw [← mul_assoc, Matrix.adjugate_mul, hd] at h
  simpa [Matrix.adjugate_fin_two,Matrix.star_eq_conjTranspose] using (congrFun (congrFun h 1) 1).symm
private theorem corners (n) (B) (h : Local n B) : B (lo n) (lo n) = star (B (hi n) (hi n)) := by
  induction n with
  | zero => exact diag ⟨B,h⟩
  | succ n ih => obtain ⟨A,C,hC,rfl⟩ := h; change A.val 0 0 * C (lo n) (lo n) = star (A.val 1 1 * C (hi n) (hi n)); rw [diag A,ih C hC,star_mul,mul_comm]
theorem OMA.solution : type_of% @OMA.S_mo_314750.main := by
  intro n
  refine ⟨emb n, ?_, ?_⟩
  · intro U V h; apply Subtype.ext; ext i j; exact congrArg (fun T : SU (Reg (n+1)) => T.val (.inl i) (.inl j)) h
  · intro U h
    obtain ⟨A,B,hB,e⟩ := h
    have bot (i j : Reg n) : (1 : Matrix (Reg n) (Reg n) ℂ) i j = A.val 1 1 * B i j := congrArg (fun M : Matrix (Reg (n+1)) (Reg (n+1)) ℂ => M (.inr i) (.inr j)) e
    have top (i j : Reg n) : U.val i j = A.val 0 0 * B i j := congrArg (fun M : Matrix (Reg (n+1)) (Reg (n+1)) ℂ => M (.inl i) (.inl j)) e
    have l := bot (lo n) (lo n); have r := bot (hi n) (hi n)
    simp only [one_apply_eq] at l r
    have nz : B (hi n) (hi n) ≠ 0 := by intro z; simp [z] at r
    have eqB : B (lo n) (lo n) = B (hi n) (hi n) := by exact mul_left_cancel₀ (by intro z; simp [z] at r) (l.symm.trans r)
    have s := congrArg star r
    simp only [star_one,star_mul,← corners n B hB,eqB,← diag A] at s
    have eqA : A.val 0 0 = A.val 1 1 := mul_right_cancel₀ nz (by rw [mul_comm]; exact s.symm.trans r)
    apply Subtype.ext; ext i j; exact (top i j).trans (eqA ▸ (bot i j).symm)
