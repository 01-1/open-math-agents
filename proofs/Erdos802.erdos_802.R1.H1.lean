import OMAReductions.R_Erdos802_erdos_802_R1

-- Credit: @Oceanswave
/-! Markov degree trimming, greedy maximal independent set for sparse graphs (`averageDegree < 4`),
and pure-`ℕ` dense-regime transfer for `Erdos802.erdos_802.R1.H1`. -/

open Real SimpleGraph
open scoped Classical

private lemma ordered_edges_card_eq_edgeFinset_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card =
    G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    have hlt₁ := (Finset.mem_filter.mp h₁).2.1
    have hlt₂ := (Finset.mem_filter.mp h₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩

private lemma greedy_indep_of_max_deg {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (D : ℕ) (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ D) :
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ S.card ≤ (D + 1) * I.card := by
  let F := S.powerset.filter fun I : Finset (Fin n) => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := F.exists_maximal hFne
  have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
  have hIindep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := (Finset.mem_filter.mp hI_mem).2
  have hcover : S ⊆ I.biUnion (fun u => insert u (S.filter (G.Adj u))) := by
    intro v hv
    by_cases hvI : v ∈ I
    · exact Finset.mem_biUnion.mpr ⟨v, hvI, Finset.mem_insert_self v _⟩
    · have hnotF : insert v I ∉ F := fun hmem =>
        hvI (hI_max hmem (Finset.subset_insert v I) (Finset.mem_insert_self v I))
      have hsub : insert v I ∈ S.powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hv, hIS⟩)
      have hnotind : ¬ (∀ x ∈ insert v I, ∀ y ∈ insert v I, ¬ G.Adj x y) :=
        fun h => hnotF (Finset.mem_filter.mpr ⟨hsub, h⟩)
      push Not at hnotind
      obtain ⟨x, hx, y, hy, hxy⟩ := hnotind
      rcases Finset.mem_insert.mp hx with rfl | hxI <;>
        rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact (G.loopless.irrefl _ hxy).elim
      · exact Finset.mem_biUnion.mpr ⟨y, hyI,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv, hxy.symm⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hxI,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv, hxy⟩)⟩
      · exact (hIindep x hxI y hyI hxy).elim
  refine ⟨I, hIS, hIindep, ?_⟩
  calc S.card ≤ (I.biUnion (fun u => insert u (S.filter (G.Adj u)))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ u ∈ I, (insert u (S.filter (G.Adj u))).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ I, (D + 1) := Finset.sum_le_sum fun u hu => by
        have h1 : (insert u (S.filter (G.Adj u))).card ≤ (S.filter (G.Adj u)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 := hdeg u (hIS hu)
        omega
    _ = I.card * (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (D + 1) * I.card := Nat.mul_comm _ _

private lemma log_div_self_le_one (t : ℝ) (ht : 0 ≤ t) : Real.log t / t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [div_le_one hpos]
    linarith [Real.log_le_sub_one_of_pos hpos]

private lemma sparse_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hE : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card < 2 * n) :
    (1 / 16 : ℝ) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤
      (G.indepNum : ℝ) := by
  have havg_nn : (0 : ℝ) ≤ (G.averageDegree : ℝ) := by
    have hq : (0 : ℚ) ≤ G.averageDegree := by
      unfold SimpleGraph.averageDegree
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast hq
  let E := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card
  have hsum_deg : ∑ v : Fin n, G.degree v = 2 * E := by
    rw [G.sum_degrees_eq_twice_card_edges, ← ordered_edges_card_eq_edgeFinset_card G]
  let S := Finset.univ.filter fun v : Fin n => G.degree v ≤ 7
  have hmarkov : 8 * (Finset.univ \ S).card ≤ 2 * E := by
    calc 8 * (Finset.univ \ S).card
        = ∑ _v ∈ Finset.univ \ S, 8 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Finset.univ \ S, G.degree v := Finset.sum_le_sum fun v hv => by
            have hnotS : v ∉ S := (Finset.mem_sdiff.mp hv).2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS
            omega
      _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * E := hsum_deg
  have hScard_sub : (Finset.univ \ S).card + S.card = n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hS_ge : n ≤ 2 * S.card := by omega
  obtain ⟨I, _, hIind, hSI⟩ := greedy_indep_of_max_deg G S 7 (fun v hv => by
    have hdv : G.degree v ≤ 7 := (Finset.mem_filter.mp hv).2
    have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v := fun w hw =>
      (SimpleGraph.mem_neighborFinset G v w).mpr (Finset.mem_filter.mp hw).2
    exact (Finset.card_le_card hsub).trans hdv)
  have hI_le : I.card ≤ G.indepNum :=
    SimpleGraph.IsIndepSet.card_le_indepNum (fun u hu v hv _ => hIind u hu v hv)
  have hn_le : (n : ℝ) ≤ 16 * (G.indepNum : ℝ) := by
    have : n ≤ 16 * G.indepNum := by omega
    exact_mod_cast this
  have hlog1 := log_div_self_le_one (G.averageDegree : ℝ) havg_nn
  have h1 : (1 / 16 : ℝ) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤
      (1 / 16 : ℝ) * 1 * (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) := by positivity
    nlinarith
  linarith

theorem OMA.solution : OMA.R_Erdos802_erdos_802_R1.H1 := by
  intro h2 r
  by_cases hr : r < 3
  · refine ⟨1 / 16, by norm_num, fun n G hcf => ?_⟩
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hE0 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card = 0 := by
        interval_cases r
        · exact absurd hcf SimpleGraph.not_cliqueFree_zero
        · have hempty : IsEmpty (Fin n) := SimpleGraph.cliqueFree_one.mp hcf
          exact (hempty.false ⟨0, by omega⟩).elim
        · have hbot : G = ⊥ := SimpleGraph.cliqueFree_two.mp hcf
          subst hbot
          simp
      exact sparse_bound G (by omega)
  · obtain ⟨C, hC1, hC⟩ := h2 r (by omega)
    let c : ℝ := min (1 / 16 : ℝ) (1 / (C : ℝ))
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    refine ⟨c, hc_pos, fun n G hcf => ?_⟩
    by_cases hn0 : n = 0
    · subst hn0; simp
    · let E := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card
      by_cases hE_lt : E < 2 * n
      · have hsp := sparse_bound G hE_lt
        by_cases hlog_nn : 0 ≤ Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)
        · have hc_le : c ≤ 1 / 16 := min_le_left _ _
          have hmul : c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤
              (1 / 16 : ℝ) * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) := by
            have : 0 ≤ (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) :=
              mul_nonneg hlog_nn (Nat.cast_nonneg n)
            nlinarith
          exact hmul.trans hsp
        · push Not at hlog_nn
          have hneg : c * (Real.log (G.averageDegree : ℝ) / (G.averageDegree : ℝ)) * (n : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hlog_nn.le)
              (Nat.cast_nonneg n)
          exact hneg.trans (Nat.cast_nonneg _)
      · have hE_ge : 2 * n ≤ E := by omega
        have hcf' : ∀ s : Finset (Fin n), s.card = r → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v := by
          intro s hs
          by_contra hall
          push Not at hall
          exact hcf s ⟨fun u hu v hv hne => hall u hu v hv hne, hs⟩
        obtain ⟨I, hIind, hineq⟩ := hC n G hcf' (by omega) hE_ge
        have hI_le : I.card ≤ G.indepNum :=
          SimpleGraph.IsIndepSet.card_le_indepNum (fun u hu v hv _ => hIind u hu v hv)
        have hsum_deg : ∑ v : Fin n, G.degree v = 2 * E := by
          rw [G.sum_degrees_eq_twice_card_edges, ← ordered_edges_card_eq_edgeFinset_card G]
        have havg_eq : (G.averageDegree : ℝ) = (2 * (E : ℝ)) / (n : ℝ) := by
          unfold SimpleGraph.averageDegree
          rw [Fintype.card_fin]
          push_cast
          have hsum_r : ∑ v : Fin n, (G.degree v : ℝ) = 2 * (E : ℝ) := by exact_mod_cast hsum_deg
          rw [hsum_r]
        let d := 2 * E / n
        have hd4 : 4 ≤ d := by
          dsimp only [d]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by omega)
        have hlog2_ge2 : 2 ≤ Nat.log 2 d :=
          (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
        have ht_lt : (2 * (E : ℝ)) / (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 d + 2) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hdiv_lt : (2 * (E : ℝ)) / (n : ℝ) < (d : ℝ) + 1 := by
            rw [div_lt_iff₀ hn_pos]
            have hmod := Nat.div_add_mod (2 * E) n
            have hmlt := Nat.mod_lt (2 * E) (by omega : 0 < n)
            have hnat : 2 * E < (d + 1) * n := by
              have : d * n + 2 * E % n = 2 * E := by rw [mul_comm]; exact hmod
              nlinarith
            exact_mod_cast hnat
          have hd_lt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by omega) d
          have hnat2 : d + 1 ≤ 2 ^ (Nat.log 2 d + 2) := by
            have : 2 ^ (Nat.log 2 d + 2) = 2 * 2 ^ (Nat.log 2 d + 1) := by ring
            omega
          have hreal2 : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 d + 2) := by exact_mod_cast hnat2
          push_cast at hreal2
          linarith
        have hlog_le : Real.log ((2 * (E : ℝ)) / (n : ℝ)) ≤ 2 * (Nat.log 2 d : ℝ) := by
          have ht_pos : (0 : ℝ) < (2 * (E : ℝ)) / (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
            positivity
          have h1 : Real.log ((2 * (E : ℝ)) / (n : ℝ)) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 d + 2)) :=
            Real.log_le_log ht_pos ht_lt.le
          rw [Real.log_pow] at h1
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
              _ = 1 := Real.log_exp 1
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have h2 : ((Nat.log 2 d + 2 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (Nat.log 2 d : ℝ) := by
            have hle_nat : ((Nat.log 2 d + 2 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 d : ℝ) := by
              have : Nat.log 2 d + 2 ≤ 2 * Nat.log 2 d := by omega
              exact_mod_cast this
            nlinarith
          exact h1.trans h2
        have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hreal_ineq : (n : ℝ) ^ 2 * (Nat.log 2 d : ℝ) ≤ (C : ℝ) * (E : ℝ) * (G.indepNum : ℝ) := by
          have h1 : n ^ 2 * Nat.log 2 d ≤ C * E * G.indepNum :=
            hineq.trans (Nat.mul_le_mul_left (C * E) hI_le)
          exact_mod_cast h1
        have hc_leC : c ≤ 1 / (C : ℝ) := min_le_right _ _
        have hlog_nn : 0 ≤ Real.log ((2 * (E : ℝ)) / (n : ℝ)) := by
          apply Real.log_nonneg
          rw [one_le_div hn_pos]
          have : n ≤ 2 * E := by omega
          exact_mod_cast this
        rw [havg_eq]
        have hstep1 : c * (Real.log ((2 * (E : ℝ)) / (n : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ) ≤
            (1 / (C : ℝ)) * ((2 * (Nat.log 2 d : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ) := by
          have ht_pos : (0 : ℝ) < (2 * (E : ℝ)) / (n : ℝ) := by positivity
          have hdiv_le : Real.log ((2 * (E : ℝ)) / (n : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ)) ≤
              (2 * (Nat.log 2 d : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ)) :=
            div_le_div_of_nonneg_right hlog_le ht_pos.le
          have hdiv_nn : 0 ≤ Real.log ((2 * (E : ℝ)) / (n : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ)) :=
            div_nonneg hlog_nn ht_pos.le
          calc c * (Real.log ((2 * (E : ℝ)) / (n : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ)
              ≤ (1 / (C : ℝ)) * (Real.log ((2 * (E : ℝ)) / (n : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_leC hdiv_nn) hn_pos.le
            _ ≤ (1 / (C : ℝ)) * ((2 * (Nat.log 2 d : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hn_pos.le
        have hstep2 : (1 / (C : ℝ)) * ((2 * (Nat.log 2 d : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ) ≤
            (G.indepNum : ℝ) := by
          have hsimp : (1 / (C : ℝ)) * ((2 * (Nat.log 2 d : ℝ)) / ((2 * (E : ℝ)) / (n : ℝ))) * (n : ℝ) =
              ((n : ℝ) ^ 2 * (Nat.log 2 d : ℝ)) / ((C : ℝ) * (E : ℝ)) := by
            field_simp
          rw [hsimp, div_le_iff₀ (by positivity)]
          linarith
        exact hstep1.trans hstep2
