import OMAStatements.S_mo_342872
import Mathlib

/-! A three-vertex quiver with five parallel arrows on each of its two steps. -/

namespace QuiverMagnitudeProof

open OMA.S_mo_342872

variable {n : ℕ} (a : ArrowCounts n)

private abbrev CornerBasis (i j : Fin n) :=
  Fin (if i = j then 1 else 0) ⊕ Fin (a i j)

private def originPath {i j : Fin n} (h : i = j) : ShortPath a i j := by
  let _ := quiverOf a
  subst j
  exact ⟨.nil, by simp⟩

private def edgePath {i j : Fin n} (e : Fin (a i j)) : ShortPath a i j := by
  let _ := quiverOf a
  exact ⟨.cons .nil e, by simp⟩

private theorem originIndex {i j : Fin n} (k : Fin (if i = j then 1 else 0)) : i = j := by
  by_contra h
  simpa [h] using k.isLt

private def decode {i j : Fin n} (v : CornerBasis a i j) : ShortPath a i j :=
  match v with
  | .inl k => originPath a (originIndex k)
  | .inr e => edgePath a e

private theorem origin_ne_edge {i j : Fin n} (h : i = j) (e : Fin (a i j)) :
    originPath a h ≠ edgePath a e := by
  let _ := quiverOf a
  subst j
  intro he
  have hlen := congrArg (fun z : ShortPath a i i => z.val.length) he
  change 0 = 1 at hlen
  omega

theorem decode_bijective (i j : Fin n) : Function.Bijective (@decode n a i j) := by
  let _ := quiverOf a
  constructor
  · rintro (k | e) (l | f) h
    · have hij := originIndex k
      subst j
      congr 1
      apply Fin.ext
      have hk : k.val < 1 := by simpa using k.isLt
      have hl : l.val < 1 := by simpa using l.isLt
      omega
    · exact (origin_ne_edge a (originIndex k) f h).elim
    · exact (origin_ne_edge a (originIndex l) e h.symm).elim
    · congr 1
      have he := congrArg Subtype.val h
      exact Quiver.Path.hom_heq_of_cons_eq_cons he |>.eq
  · rintro ⟨p, hp⟩
    cases p with
    | nil =>
      exact ⟨.inl ⟨0, by simp⟩, rfl⟩
    | @cons v j q e =>
      cases q with
      | nil => exact ⟨.inr e, rfl⟩
      | cons r f => simp at hp

private noncomputable def pathEquiv (i j : Fin n) :
    CornerBasis a i j ≃ ShortPath a i j :=
  Equiv.ofBijective _ (decode_bijective a i j)

def arrows (m : ℕ) : ArrowCounts 3 :=
  fun i j => if i.val + 1 = j.val then m else 0

private theorem uphill (m : ℕ) (i j : Fin 3) (e : Fin (arrows m i j)) :
    i.val < j.val := by
  have he := e.isLt
  simp only [arrows] at he
  split at he <;> omega

theorem pathBound (m : ℕ) : boundedPathLengths (arrows m) := by
  let _ := quiverOf (arrows m)
  refine ⟨2, fun i j p => ?_⟩
  have h : i.val + p.length ≤ j.val := by
    induction p with
    | nil => simp
    | @cons v w p e ih =>
      have hinc := uphill m v w e
      rw [Quiver.Path.length_cons]
      omega
  have hj := j.isLt
  omega

private theorem cornerRank {n : ℕ} (a : ArrowCounts n) (i j : Fin n) :
    Module.finrank ℂ (ShortPath a i j → ℂ) = (if i = j then 1 else 0) + a i j := by
  rw [(LinearEquiv.funCongrLeft ℂ ℂ (pathEquiv a i j)).finrank_eq]
  simp [CornerBasis]

private theorem cornerCard (u v : ℕ) (s : Fintype (Fin u ⊕ Fin v)) :
    @Fintype.card _ s = u + v := by
  exact (@Fintype.card_congr _ _ s _ (finSumFinEquiv : Fin u ⊕ Fin v ≃ Fin (u+v))).trans
    (Fintype.card_fin _)

theorem algebraDimension (m : ℕ) :
    Module.finrank ℂ (UnderlyingSpace (arrows m)) = 3 + 2*m := by
  classical
  let e := Equiv.sigmaCongrRight fun ij : Fin 3 × Fin 3 => pathEquiv (arrows m) ij.1 ij.2
  unfold UnderlyingSpace
  rw [(LinearEquiv.funCongrLeft ℂ ℂ e).finrank_eq]
  rw [Module.finrank_pi, Fintype.card_sigma]
  calc
    _ = ∑ ij : Fin 3 × Fin 3, ((if ij.1 = ij.2 then 1 else 0) + arrows m ij.1 ij.2) := by
      apply Finset.sum_congr rfl
      intro ij _
      exact cornerCard _ _ _
    _ = _ := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, arrows]
      omega

private theorem cartan_eq (m : ℕ) :
    cartan (arrows m) = !![(1:ℚ), m, 0; 0, 1, m; 0, 0, 1] := by
  ext i j
  change (Module.finrank ℂ (ShortPath (arrows m) i j → ℂ) : ℚ) = _
  rw [cornerRank]
  fin_cases i <;> fin_cases j <;> simp [arrows]

theorem algebraMagnitude (m : ℕ) :
    magnitude (arrows m) = 3 - 2*(m:ℚ) + (m:ℚ)^2 := by
  let B : Matrix (Fin 3) (Fin 3) ℚ := !![1, -(m:ℚ), (m:ℚ)^2; 0, 1, -(m:ℚ); 0, 0, 1]
  have inv : (cartan (arrows m))⁻¹ = B := by
    apply Matrix.inv_eq_right_inv
    rw [cartan_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  unfold magnitude
  rw [inv]
  simp [B, Fin.sum_univ_three]
  ring

end QuiverMagnitudeProof

theorem OMA.solution : type_of% @OMA.S_mo_342872.main := by
  open QuiverMagnitudeProof in
    refine ⟨3, arrows 5, pathBound 5, ?_⟩
  rw [QuiverMagnitudeProof.algebraDimension, QuiverMagnitudeProof.algebraMagnitude]
  norm_num
