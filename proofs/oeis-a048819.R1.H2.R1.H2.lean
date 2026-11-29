import OMAReductions.R_oeis_a048819_R1_H2_R1

open Set

namespace MinkowskiBands

private noncomputable def leftMap (t : ℝ) : ℝ := t / (1 + t)
private noncomputable def rightMap (t : ℝ) : ℝ := 1 / (2 - t)

private abbrev unitInterval : Set ℝ := Icc 0 1

private theorem left_mem {x : ℝ} (hx : x ∈ unitInterval) :
    leftMap x ∈ unitInterval := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  exact ⟨div_nonneg hx.1 hp.le, (div_le_iff₀ hp).2 (by linarith)⟩

private theorem right_mem {x : ℝ} (hx : x ∈ unitInterval) :
    rightMap x ∈ unitInterval := by
  have hp : 0 < 2 - x := by linarith [hx.2]
  exact ⟨div_nonneg (by norm_num) hp.le, (div_le_iff₀ hp).2 (by linarith [hx.2])⟩

private theorem left_mono : MonotoneOn leftMap unitInterval := by
  intro x hx y hy hxy
  unfold leftMap
  apply (div_le_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])).2
  nlinarith

private theorem right_mono : MonotoneOn rightMap unitInterval := by
  intro x hx y hy hxy
  unfold rightMap
  apply (div_le_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])).2
  linarith

private theorem left_continuous : ContinuousOn leftMap unitInterval := by
  unfold leftMap
  exact continuous_id.continuousOn.div (continuous_const.add continuous_id).continuousOn
    (fun x hx => by dsimp; linarith [hx.1])

private theorem right_continuous : ContinuousOn rightMap unitInterval := by
  unfold rightMap
  exact continuous_const.continuousOn.div (continuous_const.sub continuous_id).continuousOn
    (fun x hx => by dsimp; linarith [hx.2])

private theorem reflect_mem {t : ℝ} (ht : t ∈ unitInterval) :
    1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem right_equation (f : ℝ → ℝ)
    (hL : ∀ t ∈ unitInterval, f (leftMap t) = f t / 2)
    (hS : ∀ t ∈ unitInterval, f (1 - t) = 1 - f t) :
    ∀ t ∈ unitInterval, f (rightMap t) = f t / 2 + 1 / 2 := by
  intro t ht
  have hden : 2 - t ≠ 0 := by linarith [ht.2]
  have heq : 1 - leftMap (1 - t) = rightMap t := by
    unfold leftMap rightMap
    rw [show 1 + (1 - t) = 2 - t by ring]
    field_simp [hden]
    ring
  rw [← heq, hS _ (left_mem (reflect_mem ht)), hL _ (reflect_mem ht), hS _ ht]
  ring

private structure Box where
  left : ℝ
  right : ℝ
  lo : ℝ
  hi : ℝ

private structure Valid (f : ℝ → ℝ) (b : Box) : Prop where
  left_mem : b.left ∈ unitInterval
  right_mem : b.right ∈ unitInterval
  ordered : b.left ≤ b.right
  bounds : ∀ x ∈ Icc b.left b.right, f x ∈ Icc b.lo b.hi

private noncomputable def mapBox (g : ℝ → ℝ) (c : ℝ) (b : Box) : Box :=
  ⟨g b.left, g b.right, b.lo / 2 + c, b.hi / 2 + c⟩

private theorem transport {f g : ℝ → ℝ} {c : ℝ} {b : Box}
    (hg : ContinuousOn g unitInterval) (hm : MonotoneOn g unitInterval)
    (hs : MapsTo g unitInterval unitInterval)
    (he : ∀ x ∈ unitInterval, f (g x) = f x / 2 + c)
    (hb : Valid f b) : Valid f (mapBox g c b) := by
  refine ⟨hs hb.left_mem, hs hb.right_mem, hm hb.left_mem hb.right_mem hb.ordered, ?_⟩
  intro x hx
  have hsub : Icc b.left b.right ⊆ unitInterval :=
    Icc_subset_Icc hb.left_mem.1 hb.right_mem.2
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hb.ordered (hg.mono hsub) hx
  have hv := hb.bounds t ht
  change f (g t) ∈ Icc (b.lo / 2 + c) (b.hi / 2 + c)
  rw [he t (hsub ht)]
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

private inductive Side
  | L | R

private noncomputable def box : List Side → Box
  | [] => ⟨0, 1, 0, 1⟩
  | .L :: rest => mapBox leftMap 0 (box rest)
  | .R :: rest => mapBox rightMap (1 / 2) (box rest)

private theorem boxes_valid {f : ℝ → ℝ}
    (hbase : ∀ x ∈ unitInterval, f x ∈ unitInterval)
    (hL : ∀ t ∈ unitInterval, f (leftMap t) = f t / 2)
    (hR : ∀ t ∈ unitInterval, f (rightMap t) = f t / 2 + 1 / 2) :
    ∀ path, Valid f (box path) := by
  intro path
  induction path with
  | nil =>
    refine ⟨?_, ?_, ?_, hbase⟩ <;> norm_num [box, unitInterval]
  | cons s path ih =>
    cases s with
    | L =>
      exact transport left_continuous left_mono (fun _ hx => left_mem hx)
        (fun x hx => by simpa only [add_zero] using hL x hx) ih
    | R =>
      exact transport right_continuous right_mono (fun _ hx => right_mem hx) hR ih

theorem certificate : OMA.R_oeis_a048819_R1_H2_R1.H2 := by
  intro f hc hL hS
  have hupper := OMA.R_oeis_a048819_R1_H2_R1.minkBound f hc hL hS
  have hbase : ∀ x ∈ unitInterval, f x ∈ unitInterval := by
    intro x hx
    refine ⟨?_, hupper x hx⟩
    linarith [hupper (1 - x) (reflect_mem hx), hS x hx]
  have hgood := boxes_valid hbase hL (right_equation f hL hS)
  have b1 : ∀ x ∈ Icc (1/4 : ℝ) (2/7), f x ∈ Icc (1/8 : ℝ) (3/16) := by
    have h := (hgood [.L, .L, .R, .L]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have b2 : ∀ x ∈ Icc (2/7 : ℝ) (1/3), f x ∈ Icc (3/16 : ℝ) (1/4) := by
    have h := (hgood [.L, .L, .R, .R]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have b3 : ∀ x ∈ Icc (1/3 : ℝ) (3/8), f x ∈ Icc (1/4 : ℝ) (5/16) := by
    have h := (hgood [.L, .R, .L, .L]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have b4 : ∀ x ∈ Icc (3/8 : ℝ) (5/13), f x ∈ Icc (5/16 : ℝ) (11/32) := by
    have h := (hgood [.L, .R, .L, .R, .L]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have b5 : ∀ x ∈ Icc (5/13 : ℝ) (2/5), f x ∈ Icc (11/32 : ℝ) (3/8) := by
    have h := (hgood [.L, .R, .L, .R, .R]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have a1 : ∀ x ∈ Icc (3/7 : ℝ) (10/23), f x ∈ Icc (7/16 : ℝ) (57/128) := by
    have h := (hgood [.L, .R, .R, .R, .L, .L, .L]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have a2 : ∀ x ∈ Icc (10/23 : ℝ) (7/16), f x ∈ Icc (57/128 : ℝ) (29/64) := by
    have h := (hgood [.L, .R, .R, .R, .L, .L, .R]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have a3 : ∀ x ∈ Icc (7/16 : ℝ) (4/9), f x ∈ Icc (29/64 : ℝ) (15/32) := by
    have h := (hgood [.L, .R, .R, .R, .L, .R]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  have a4 : ∀ x ∈ Icc (4/9 : ℝ) (1/2), f x ∈ Icc (15/32 : ℝ) (1/2) := by
    have h := (hgood [.L, .R, .R, .R, .R]).bounds
    norm_num [box, mapBox, leftMap, rightMap] at h ⊢
    exact h
  intro x hx hfix
  rcases hx with hlo | hhi
  · by_cases h1 : x ≤ 2/7
    · linarith [(b1 x ⟨hlo.1.le, h1⟩).2, hlo.1]
    by_cases h2 : x ≤ 1/3
    · linarith [(b2 x ⟨(lt_of_not_ge h1).le, h2⟩).2, hlo.1]
    by_cases h3 : x ≤ 3/8
    · linarith [(b3 x ⟨(lt_of_not_ge h2).le, h3⟩).2, lt_of_not_ge h2]
    by_cases h4 : x ≤ 5/13
    · linarith [(b4 x ⟨(lt_of_not_ge h3).le, h4⟩).2, lt_of_not_ge h3]
    linarith [(b5 x ⟨(lt_of_not_ge h4).le, hlo.2⟩).2, lt_of_not_ge h4]
  · by_cases h1 : x ≤ 10/23
    · linarith [(a1 x ⟨hhi.1, h1⟩).1]
    by_cases h2 : x ≤ 7/16
    · linarith [(a2 x ⟨(lt_of_not_ge h1).le, h2⟩).1]
    by_cases h3 : x ≤ 4/9
    · linarith [(a3 x ⟨(lt_of_not_ge h2).le, h3⟩).1]
    have hhalf : x ≤ 1/2 := by linarith [hhi.2]
    linarith [(a4 x ⟨(lt_of_not_ge h3).le, hhalf⟩).1, hhi.2]

end MinkowskiBands

theorem OMA.solution : OMA.R_oeis_a048819_R1_H2_R1.H2 := MinkowskiBands.certificate
