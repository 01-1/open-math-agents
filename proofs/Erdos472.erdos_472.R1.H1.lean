import OMAReductions.R_Erdos472_erdos_472_R1

-- Credit: @Oceanswave
/-! Deterministic `ulamExtend` prefix coherence, strict monotonicity, and `List.find?` minimality
bridge (`Erdos472.erdos_472.R1.H1`). -/

private def ulamExtend (L : List ℕ) (k : ℕ) : List ℕ :=
  Nat.rec L (fun _ prev =>
    match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
    | some p => prev ++ [prev.getLastD 0 + p - 1]
    | none => prev) k

private lemma find_some_min {P : ℕ → Bool} {l : List ℕ}
    (hpw : l.Pairwise (· < ·)) (h : ∃ x ∈ l, P x = true) :
    ∃ x, l.find? P = some x ∧ x ∈ l ∧ P x = true ∧
      ∀ y ∈ l, P y = true → x ≤ y := by
  induction l with
  | nil =>
    obtain ⟨_, hx, _⟩ := h
    simp at hx
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    cases hPa : P a with
    | true =>
      refine ⟨a, by simp [List.find?, hPa], List.mem_cons_self, hPa, ?_⟩
      intro y hy _
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact le_rfl
      · exact (hpw.1 y hytl).le
    | false =>
      have htl : ∃ x ∈ tl, P x = true := by
        obtain ⟨x, hx, hPx⟩ := h
        rcases List.mem_cons.mp hx with rfl | hxtl
        · rw [hPa] at hPx; simp at hPx
        · exact ⟨x, hxtl, hPx⟩
      obtain ⟨x, hfind, hxmem, hPx, hmin⟩ := ih hpw.2 htl
      refine ⟨x, by simp [List.find?, hPa, hfind], List.mem_cons_of_mem a hxmem, hPx, ?_⟩
      intro y hy hPy
      rcases List.mem_cons.mp hy with rfl | hytl
      · rw [hPa] at hPy; simp at hPy
      · exact hmin y hytl hPy

private lemma getLastD_eq_getElem (d : ℕ) {l : List ℕ} (hne : l ≠ []) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  induction l generalizing d with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      have hne' : b :: tl' ≠ [] := List.cons_ne_nil b tl'
      change (b :: tl').getLastD a = (a :: b :: tl')[(a :: b :: tl').length - 1]'_
      rw [ih a hne']
      rfl

private lemma pairwise_lt_getLastD {l : List ℕ} (hpw : l.Pairwise (· < ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : x ≤ l.getLastD 0 := by
  rw [getLastD_eq_getElem 0 hne]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
  · simp [heq]
  · exact (List.pairwise_iff_getElem.mp hpw i (l.length - 1) hi
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) hlt).le

theorem OMA.solution : OMA.R_Erdos472_erdos_472_R1.H1 := by
  rintro ⟨L, hL_ne, hL_prime, hL_pw, hstep⟩
  -- Simultaneous invariants on ulamExtend L k
  have hinv : ∀ k : ℕ,
      (ulamExtend L k) ≠ [] ∧
      (ulamExtend L k).length = L.length + k ∧
      (∀ p ∈ ulamExtend L k, p.Prime) ∧
      (ulamExtend L k).Pairwise (· < ·) := by
    intro k
    induction k with
    | zero => exact ⟨hL_ne, by simp [ulamExtend], hL_prime, hL_pw⟩
    | succ k ih =>
      obtain ⟨hne, hlen, hprime, hpw⟩ := ih
      let prev := ulamExtend L k
      let last := prev.getLastD 0
      have hex : ∃ p ∈ prev, decide (Nat.Prime (last + p - 1)) = true := by
        obtain ⟨p, hp, hpr⟩ := hstep k
        exact ⟨p, hp, decide_eq_true hpr⟩
      obtain ⟨p, hfind, hp_mem, hp_dec, _⟩ := find_some_min hpw hex
      have hnext_eq : ulamExtend L (k + 1) = prev ++ [last + p - 1] := by
        simp only [ulamExtend]
        change (match prev.find? (fun p => decide (Nat.Prime (last + p - 1))) with
          | some p => prev ++ [last + p - 1]
          | none => prev) = prev ++ [last + p - 1]
        rw [hfind]
      have hp_prime : p.Prime := hprime p hp_mem
      have hnew_prime : (last + p - 1).Prime := of_decide_eq_true hp_dec
      have hlt_new : last < last + p - 1 := by
        have := hp_prime.two_le
        omega
      rw [hnext_eq]
      refine ⟨by simp, by simp [prev, hlen]; omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr1 | hr2
        · exact hprime r hr1
        · rw [List.mem_singleton.mp hr2]; exact hnew_prime
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        exact lt_of_le_of_lt (pairwise_lt_getLastD hpw hne ha) hlt_new
  -- Prefix coherence: ulamExtend L k is a prefix of ulamExtend L (k + 1)
  have hstep_append : ∀ k : ℕ, ∃ p ∈ ulamExtend L k,
      ulamExtend L (k + 1) = ulamExtend L k ++ [(ulamExtend L k).getLastD 0 + p - 1] ∧
      ((ulamExtend L k).getLastD 0 + p - 1).Prime ∧
      ∀ y ∈ ulamExtend L k, ((ulamExtend L k).getLastD 0 + y - 1).Prime → p ≤ y := by
    intro k
    have hpw := (hinv k).2.2.2
    have hex : ∃ p ∈ ulamExtend L k,
        decide (Nat.Prime ((ulamExtend L k).getLastD 0 + p - 1)) = true := by
      obtain ⟨p, hp, hpr⟩ := hstep k
      exact ⟨p, hp, decide_eq_true hpr⟩
    obtain ⟨p, hfind, hp_mem, hp_dec, hmin⟩ := find_some_min hpw hex
    refine ⟨p, hp_mem, ?_, of_decide_eq_true hp_dec, fun y hy hpr =>
      hmin y hy (decide_eq_true hpr)⟩
    change (match (ulamExtend L k).find? (fun p => decide (Nat.Prime ((ulamExtend L k).getLastD 0 + p - 1))) with
      | some p => ulamExtend L k ++ [(ulamExtend L k).getLastD 0 + p - 1]
      | none => ulamExtend L k) = ulamExtend L k ++ [(ulamExtend L k).getLastD 0 + p - 1]
    rw [hfind]
  have hprefix : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      ∀ i (hi₁ : i < (ulamExtend L k₁).length) (hi₂ : i < (ulamExtend L k₂).length),
        (ulamExtend L k₁)[i]'hi₁ = (ulamExtend L k₂)[i]'hi₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro i _ _; rfl
    | @step k₂ hle ih =>
      intro i hi₁ hi₂
      have hi_k2 : i < (ulamExtend L k₂).length := by
        have h1 : (ulamExtend L k₁).length = L.length + k₁ := (hinv k₁).2.1
        have h2 : (ulamExtend L k₂).length = L.length + k₂ := (hinv k₂).2.1
        have hle_nat : k₁ ≤ k₂ := hle
        omega
      rw [ih i hi₁ hi_k2]
      obtain ⟨p, _, happ, _, _⟩ := hstep_append k₂
      have hget : (ulamExtend L k₂ ++ [(ulamExtend L k₂).getLastD 0 + p - 1])[i]'(by
          rw [← happ]; exact hi₂) = (ulamExtend L k₂)[i]'hi_k2 :=
        List.getElem_append_left hi_k2
      simpa [happ] using hget.symm
  let m := L.length
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hL_ne
  let q : ℕ → ℕ := fun t =>
    (ulamExtend L t)[t]'(by have := (hinv t).2.1; omega)
  have hq_eq : ∀ k t (ht : t < (ulamExtend L k).length), q t = (ulamExtend L k)[t]'ht := by
    intro k t ht
    rcases le_total t k with hle | hle
    · exact hprefix t k hle t _ ht
    · exact (hprefix k t hle t ht _).symm
  refine ⟨m, q, ⟨hm_pos, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [hq_eq 0 i (by simpa [ulamExtend] using hi)]
    exact hL_prime _ (List.getElem_mem _)
  · intro i j hij hj
    rw [hq_eq 0 i (by simpa [ulamExtend] using lt_trans hij hj),
        hq_eq 0 j (by simpa [ulamExtend] using hj)]
    exact List.pairwise_iff_getElem.mp hL_pw i j _ _ hij
  · intro t htm
    let k := t - m
    have hlen_k : (ulamExtend L k).length = t := by
      have h1 := (hinv k).2.1
      have hkm : L.length + k = t := by dsimp only [k, m]; omega
      omega
    have hlen_k1 : (ulamExtend L (k + 1)).length = t + 1 := by
      have h1 := (hinv (k + 1)).2.1
      have hkm : L.length + (k + 1) = t + 1 := by dsimp only [k, m]; omega
      omega
    obtain ⟨p, hp_mem, happ, hnew_prime, hmin⟩ := hstep_append k
    have hlast_eq : (ulamExtend L k).getLastD 0 = q (t - 1) := by
      rw [getLastD_eq_getElem 0 (hinv k).1]
      have ht1 : t - 1 < (ulamExtend L k).length := by omega
      rw [hq_eq k (t - 1) ht1]
      congr 1; omega
    have hqt_eq : q t = q (t - 1) + p - 1 := by
      have ht_len : t < (ulamExtend L (k + 1)).length := by omega
      rw [hq_eq (k + 1) t ht_len]
      have hget : (ulamExtend L k ++ [(ulamExtend L k).getLastD 0 + p - 1])[t]'(by
          rw [← happ]; exact ht_len) = (ulamExtend L k).getLastD 0 + p - 1 := by
        rw [List.getElem_append_right (by omega)]
        simp [hlen_k]
      rw [← hlast_eq]
      simpa [happ] using hget
    obtain ⟨i₀, hi₀_len, hi₀_eq⟩ := List.getElem_of_mem hp_mem
    have hp_prime : p.Prime := (hinv k).2.2.1 p hp_mem
    refine ⟨?_, ?_⟩
    · refine ⟨by rw [hqt_eq, ← hlast_eq]; exact hnew_prime, ?_, ?_⟩
      · have := hp_prime.two_le; omega
      · refine ⟨i₀, by omega, ?_⟩
        rw [hqt_eq, hq_eq k i₀ hi₀_len, hi₀_eq]
    · rintro r ⟨hr_prime, _, i, hit, rfl⟩
      have hi_len : i < (ulamExtend L k).length := by omega
      have hqi_mem : q i ∈ ulamExtend L k := by
        rw [hq_eq k i hi_len]
        exact List.getElem_mem hi_len
      have hple : p ≤ q i := hmin (q i) hqi_mem (by rw [hlast_eq]; exact hr_prime)
      rw [hqt_eq]
      omega
