import OMAStatements.S_mo_473523

namespace OMA.X_mo_473523

open Set TopologicalSpace

theorem result : type_of% @OMA.S_mo_473523.main := by
  intro X _ _ _ _ H hCont hZero hAdd hMix
  classical
  have hTime (r : NNReal) : Continuous (fun x : X => H (x, r)) :=
    hCont.comp (continuous_id.prodMk continuous_const)
  have hHit (U V : Set X) (hU : IsOpen U) (hneU : U.Nonempty)
      (hV : IsOpen V) (hneV : V.Nonempty) :
      ∃ R : NNReal, ∀ r ≥ R, ∃ u ∈ U, H (u, r) ∈ V := by
    obtain ⟨v, hv⟩ := hneV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV v hv
    obtain ⟨R, hR⟩ := hMix U hU hneU ε hε
    refine ⟨R, fun r hr => ?_⟩
    obtain ⟨u, hu, huv⟩ := hR r hr v
    exact ⟨u, hu, hball (Metric.mem_ball.mpr (by simpa [dist_comm] using huv))⟩
  let B := {V : Set X | V ∈ countableBasis X ∧ V.Nonempty}
  have : Countable ↥B := ((countable_countableBasis X).mono (fun _ h => h.1)).to_subtype
  let U : ↥B × ℕ → Set X := fun p =>
    ⋃ (r : NNReal) (_ : (p.2 : NNReal) ≤ r), (fun x => H (x, r)) ⁻¹' p.1.val
  have hOpen (p : ↥B × ℕ) : IsOpen (U p) := by
    refine isOpen_iUnion fun r => isOpen_iUnion fun _ => ?_
    exact ((isBasis_countableBasis X).isOpen p.1.property.1).preimage (hTime r)
  have hDense (p : ↥B × ℕ) : Dense (U p) := by
    refine dense_iff_inter_open.mpr fun V hV hneV => ?_
    obtain ⟨R, hR⟩ := hHit V p.1.val hV hneV
      ((isBasis_countableBasis X).isOpen p.1.property.1) p.1.property.2
    let r := max R (p.2 : NNReal)
    obtain ⟨u, hu, huv⟩ := hR r (le_max_left _ _)
    exact ⟨u, hu, mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨le_max_right _ _, huv⟩⟩⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hOpen hDense).nonempty
  have hTail (s : NNReal) (V : Set X) (hV : IsOpen V) (hneV : V.Nonempty) :
      ∃ r ≥ s, H (x, r) ∈ V := by
    obtain ⟨v, hv⟩ := hneV
    obtain ⟨W, hW, hvW, hWV⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hv hV
    obtain ⟨n, hn⟩ := exists_nat_ge s
    have hx' : x ∈ U (⟨W, hW, ⟨v, hvW⟩⟩, n) := mem_iInter.mp hx _
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx'
    obtain ⟨hnr, hrW⟩ := mem_iUnion.mp hr
    exact ⟨r, hn.trans hnr, hWV hrW⟩
  refine ⟨x, ?_⟩
  have hNoRepeat (s t : NNReal) (hst : s < t) (heq : H (x, t) = H (x, s)) : False := by
    let p := t - s
    have hpos : 0 < p := tsub_pos_of_lt hst
    have hps : p + s = t := tsub_add_cancel_of_le hst.le
    have hfixS : H (H (x, s), p) = H (x, s) := by rw [← hAdd, hps, heq]
    have hfixTail (r : NNReal) (hr : s ≤ r) : H (H (x, r), p) = H (x, r) := by
      have hr' : r - s + s = r := tsub_add_cancel_of_le hr
      rw [← hr', hAdd x s (r - s), ← hAdd, add_comm p, hAdd, hfixS]
    have hfix (y : X) : H (y, p) = y := by
      by_contra hy
      let V : Set X := {z | H (z, p) ≠ z}
      have hV : IsOpen V := isOpen_ne_fun (hTime p) continuous_id
      obtain ⟨r, hr, hrV⟩ := hTail s V hV ⟨y, hy⟩
      exact hrV (hfixTail r hr)
    have hMul (m : ℕ) (y : X) : H (y, (m : NNReal) * p) = y := by
      induction m with
      | zero => simpa using hZero y
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hAdd, hfix, ih]
    obtain ⟨y, z, hyz⟩ := exists_pair_ne X
    let ε := dist y z / 3
    have hε : 0 < ε := div_pos (dist_pos.mpr hyz) (by norm_num)
    obtain ⟨R, hR⟩ := hHit (Metric.ball y ε) (Metric.ball z ε) Metric.isOpen_ball
      ⟨y, Metric.mem_ball_self hε⟩ Metric.isOpen_ball ⟨z, Metric.mem_ball_self hε⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (R / p)
    have hmr : R ≤ (m : NNReal) * p := (div_le_iff₀ hpos).1 hm
    obtain ⟨u, hu, huz⟩ := hR _ hmr
    rw [hMul] at huz
    have hu' := Metric.mem_ball.mp hu
    have huz' := Metric.mem_ball.mp huz
    have htri := dist_triangle y u z
    rw [dist_comm y u] at htri
    dsimp [ε] at hu' huz'
    linarith only [hu', huz', htri, dist_pos.mpr hyz]
  intro s t hst heq
  rcases lt_or_gt_of_ne hst with h | h
  · exact hNoRepeat s t h heq
  · exact hNoRepeat t s h heq.symm

end OMA.X_mo_473523

theorem OMA.solution : type_of% @OMA.S_mo_473523.main := by
  exact OMA.X_mo_473523.result
