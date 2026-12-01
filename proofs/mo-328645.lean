import OMAStatements.S_mo_328645
import Mathlib

open Inner OMA.S_mo_328645

theorem OMA.solution : type_of% @OMA.S_mo_328645.main := by
  intro A E _ _ _ _ _ _ _ _ _ D T _ h x y v hy hv
  have cont := CStarModule.continuous_inner (A := A) (E := E)
  have he (z : E) (hz : z ∈ adjDomain D T) : inner A z y = inner A z v := by
    obtain ⟨w, hw⟩ := hz
    have closed : IsClosed {p : E × E | inner A z p.2 = inner A w p.1} :=
      isClosed_eq (cont.comp (continuous_const.prodMk continuous_snd))
        (cont.comp (continuous_const.prodMk continuous_fst))
    have sub : closure (Set.range (fun d : D => ((d : E), T d))) ⊆
        {p : E × E | inner A z p.2 = inner A w p.1} := by
      apply closure_minimal _ closed
      rintro p ⟨d,rfl⟩
      exact hw d
    exact (sub hy).trans (sub hv).symm
  have closed : IsClosed {z : E | inner A z y = inner A z v} :=
    isClosed_eq (cont.comp (continuous_id.prodMk continuous_const))
      (cont.comp (continuous_id.prodMk continuous_const))
  have heq : inner A (y-v) y = inner A (y-v) v :=
    (closure_minimal he closed) (h (y-v))
  apply sub_eq_zero.mp
  apply (CStarModule.inner_self (A := A)).mp
  rw [CStarModule.inner_sub_right, heq, sub_self]
