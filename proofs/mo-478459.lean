import OMAStatements.S_mo_478459
import Mathlib

namespace OMA.S_mo_478459
private def split (t K N : ℕ) (x : State N) : Path (t+1) K N x ≃
    (Σ y : {y : State N // Near K x y}, Path t K N y.val) where
  toFun f := ⟨⟨f.val (0 : Fin (t+1)).succ, by
                  have h := f.property.2 (0 : Fin (t+1))
                  simpa [f.property.1] using h⟩,
                ⟨fun i => f.val i.succ, rfl, fun i => f.property.2 i.succ⟩⟩
  invFun p := ⟨Fin.cons x p.2.val, by simp, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [p.2.property.1] using p.1.property
    · simpa using p.2.property.2 j⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using f.property.1.symm
    · simp
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨f, hf, hs⟩⟩
    change f 0 = y at hf
    subst y
    rfl

private theorem allCounts (K N t : ℕ) : ∀ x : State N,
    Fintype.card (Path t K N x) = count K N t x := by
  induction t with
  | zero =>
    intro x
    change Fintype.card _ = 1
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨fun _ => x, rfl, by simp⟩, ?_⟩
    intro a
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact a.property.1
  | succ t ih =>
    intro x
    rw [Fintype.card_congr (split t K N x), Fintype.card_sigma]
    simp [count, ih]
end OMA.S_mo_478459

theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N _ _ _
  exact OMA.S_mo_478459.allCounts K N T _
