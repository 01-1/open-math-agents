import OMAStatements.S_mo_47025
import Mathlib
open Metric
 theorem OMA.solution : type_of% @OMA.S_mo_47025.main := by
  intro E F H _ _ _ _ _ _ _ _ _ _ A B b g hg
  dsimp only
  classical
  let S := LinearMap.range A.toLinearMap
  let p := fun y : F => S.starProjection (b - B y)
  let r := fun y : F => ‖b - B y - p y‖
  have lift (y : F) : ∃ x, A x = p y := (S.orthogonalProjectionOnto (b - B y)).property
  have eqr (x : E) (y : F) (h : A x = p y) : ‖A x + B y - b‖ = r y := by
    dsimp only [r]; rw [h, ← norm_neg]; congr 1; abel
  have best (u : E) (v : F) : r v ≤ ‖A u + B v - b‖ := by
    have hu : A u ∈ S := ⟨u,rfl⟩
    calc r v = ⨅ w : S, ‖(b - B v) - (w : H)‖ := Submodule.starProjection_minimal _
         _ ≤ ‖b - B v - A u‖ := ciInf_le (bddBelow_def.mpr ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩) (⟨A u,hu⟩ : S)
         _ = _ := by rw [← norm_neg]; congr 1; abel
  have hs : (sphere (0 : F) g).Nonempty := NormedSpace.sphere_nonempty.mpr hg
  have hc : Continuous r := by unfold r p; fun_prop
  have mem (v : F) : v ∈ sphere (0 : F) g ↔ ‖v‖ = g := by simp [Metric.mem_sphere]
  constructor
  · obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0:F) g).exists_isMinOn hs hc.continuousOn
    obtain ⟨x,hx⟩ := lift y
    refine ⟨x,y,(mem y).mp hy,hx,?_⟩
    intro u v hv
    rw [eqr _ _ hx]; exact ((isMinOn_iff.mp hm) v ((mem v).mpr hv)).trans (best u v)
  · intro δ hδ
    constructor
    · obtain ⟨t,ht,hf,hc⟩ := Metric.finite_approx_of_totallyBounded (isCompact_sphere (0:F) g).totallyBounded δ hδ
      refine ⟨hf.toFinset,fun y hy => (mem y).mp (ht (hf.mem_toFinset.mp hy)),?_⟩
      intro v hv
      have hh := hc ((mem v).mpr hv)
      simp only [Set.mem_iUnion, Metric.mem_ball] at hh
      obtain ⟨y,hy,hd⟩ := hh
      exact ⟨y,hf.mem_toFinset.mpr hy,by rw [← dist_eq_norm,dist_comm]; exact hd.le⟩
    · intro T hT
      obtain ⟨v0,h0⟩ := hs
      obtain ⟨z0,hz0,_⟩ := hT.2 v0 ((mem v0).mp h0)
      obtain ⟨y,hy,hm⟩ := T.exists_min_image r ⟨z0,hz0⟩
      obtain ⟨x,hx⟩ := lift y
      refine ⟨y,hy,x,hx,hm,?_⟩
      intro u v hv
      obtain ⟨z,hz,hd⟩ := hT.2 v hv
      rw [eqr _ _ hx]
      calc r y ≤ r z := hm z hz
           _ ≤ ‖A u + B z - b‖ := best u z
           _ = ‖(A u + B v - b) + B (z-v)‖ := by rw [map_sub]; congr 1; abel
           _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg B))) _)
