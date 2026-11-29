import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2
-- Credit: @t1c1
-- Double counting of incidences: summing the degrees of the points of W equals summing, over the
-- lines of A', the number of points of W on each line, and that number is 1 by hypothesis.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H1
  intro W0 W1 A' h
  constructor
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl (fun L hL => ?_)).trans (by simp : ∑ _L ∈ A', 1 = A'.card)
    have h0 := (h L hL).1
    rwa [Finset.card_filter] at h0
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl (fun L hL => ?_)).trans (by simp : ∑ _L ∈ A', 1 = A'.card)
    have h1 := (h L hL).2
    rwa [Finset.card_filter] at h1
