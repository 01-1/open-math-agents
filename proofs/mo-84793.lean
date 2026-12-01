import OMAStatements.S_mo_84793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84793.main := by
  classical
  intro n X Y F
  let C := Fin (n+2)
  let d (x : X) : X → C := fun t => if t = x then ⊤ else ⊥
  constructor
  · rintro ⟨g, hg, _⟩
    refine ⟨fun c => hg _, fun f h => ?_, fun I a => ?_⟩
    · rw [hg, hg f, hg h]; rfl
    · funext y; simp only [hg, Function.comp_apply, iSup_apply]
  · rintro ⟨hc, hm, hs⟩
    have hd : (⨆ x, d x) = (fun _ => ⊤) := by
      funext t
      rw [iSup_apply]; apply top_unique
      simpa [d] using (le_iSup (fun x => d x t) t)
    have htop (y : Y) : (⨆ x, F (d x) y) = ⊤ := by
      rw [← iSup_apply, ← hs, hd]; exact congrFun (hc _) y
    have hex (y : Y) : ∃ x, F (d x) y ≠ ⊥ := by
      by_contra! h
      exact (bot_ne_top : (⊥ : C) ≠ ⊤) ((iSup_eq_bot.mpr h).symm.trans (htop y))
    choose g hg using hex
    have hoff (y : Y) (x : X) (hx : x ≠ g y) : F (d x) y = ⊥ := by
      have he : d x ⊓ d (g y) = fun _ => ⊥ := by
        funext t; by_cases h : t = x
        · subst t; simp [Pi.inf_apply, d, hx]
        · simp [Pi.inf_apply, d, h]
      have e := congrFun (hm (d x) (d (g y))) y
      rw [he, hc] at e
      change ⊥ = min (F (d x) y) (F (d (g y)) y) at e
      rcases le_total (F (d x) y) (F (d (g y)) y) with hl | hl
      · simpa [min_eq_left hl] using e.symm
      · exact (hg y (by simpa [min_eq_right hl] using e.symm)).elim
    have hon (y : Y) : F (d (g y)) y = ⊤ := by
      apply top_unique
      rw [← htop y]; apply iSup_le; intro x
      by_cases hx : x = g y
      · simp [hx]
      · simp [hoff y x hx]
    have result (f : X → C) : F f = f ∘ g := by
      funext y
      change F f y = f (g y)
      have he : f ⊓ d (g y) = (fun _ => f (g y)) ⊓ d (g y) := by
        funext t; by_cases h : t = g y <;> simp [Pi.inf_apply, d, h]
      have e := congrArg (fun a => F a y) he
      change F (f ⊓ d (g y)) y = F ((fun _ => f (g y)) ⊓ d (g y)) y at e
      simpa only [hm, Pi.inf_apply, hc, hon, inf_top_eq] using e
    refine ⟨g, result, ?_⟩
    intro g' hg'; funext y; by_contra h
    have e := congrFun ((hg' (d (g y))).symm.trans (result _)) y
    simpa [d, Function.comp_apply, h] using e
