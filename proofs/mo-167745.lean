import OMAStatements.S_mo_167745
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_167745.main := by
  intro E _ _ _ f D x hf hD hx
  constructor
  · intro hm
    have hc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    let S : Set (E × ℝ) := {p | f p.1 < p.2}
    have hs : Convex ℝ S := by
      intro p hp q hq a b ha hb hab
      change f (a • p.1 + b • q.1) < a * p.2 + b * q.2
      change f p.1 < p.2 at hp
      change f q.1 < q.2 at hq
      apply lt_of_le_of_lt (hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
      simp only [smul_eq_mul]
      rcases lt_or_eq_of_le ha with h|h
      · nlinarith [mul_pos h (sub_pos.mpr hp), mul_nonneg hb (sub_nonneg.mpr hq.le)]
      · subst a; simp_all
    have ho : IsOpen S := isOpen_lt (hc.comp continuous_fst) continuous_snd
    let T : Set (E × ℝ) := D ×ˢ {f x}
    have ht : Convex ℝ T := hD.prod (convex_singleton _)
    have hd : Disjoint S T := by
      apply Set.disjoint_left.mpr
      rintro ⟨y,t⟩ h ⟨hy, rfl⟩
      exact (not_lt_of_ge (hm y hy)) h
    obtain ⟨L,u,hL,hT⟩ := geometric_hahn_banach_open hs ho ht hd
    let g := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let c := L (0,1)
    have split (z : E) (t : ℝ) : L (z,t) = g z + t*c := by
      change L (z,t) = L (z,0) + t * L (0,1)
      rw [← smul_eq_mul, ← L.map_smul, ← map_add]; simp
    have lo (y) (hy : y ∈ D) : u ≤ g y + f x*c := by
      rw [← split]; exact hT (y,f x) ⟨hy,rfl⟩
    have hi (z) (t) (ht' : f z < t) : g z + t*c < u := by
      rw [← split]; exact hL (z,t) ht'
    have hn : c < 0 := by linarith [lo x hx, hi x (f x+1) (by linarith)]
    have bound (z) : g z + f z*c ≤ u := by
      have hm' : f z ∈ closure (Set.Ioi (f z)) := by simp [closure_Ioi]
      apply ContinuousWithinAt.closure_le (f := fun t : ℝ => g z + t*c) (g := fun _ => u) hm' (by fun_prop) (by fun_prop)
      exact fun t ht => (hi z t ht).le
    refine ⟨(-c)⁻¹ • g, ?_, ?_⟩
    · intro z
      change f x + (-c)⁻¹ * g (z-x) ≤ f z
      rw [map_sub, ← div_eq_inv_mul]
      have h := (div_le_iff₀ (neg_pos.mpr hn)).2 (show g z - g x ≤ (f z-f x)*(-c) by linarith [bound z,lo x hx])
      linarith
    · intro y hy
      change 0 ≤ (-c)⁻¹ * g (y-x)
      rw [map_sub]
      apply mul_nonneg (inv_nonneg.mpr (neg_nonneg.mpr hn.le))
      linarith [lo y hy,bound x]
  · rintro ⟨v,h,k⟩ y hy
    linarith [h y,k y hy]
