import OMAStatements.S_mo_448118

open OMA.S_mo_448118

namespace OMA.P448118

/-- Path graph on `Fin M`. -/
def pathGraph (M : ℕ) : SimpleGraph (Fin M) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm.symm _ _ h := h.symm
  loopless.irrefl a h := by omega

lemma pathGraph_reachable_zero {M : ℕ} (hM : 0 < M) :
    ∀ a : Fin M, (pathGraph M).Reachable ⟨0, hM⟩ a := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))

lemma pathGraph_connected {M : ℕ} (hM : 0 < M) : (pathGraph M).Connected := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨fun a b => (pathGraph_reachable_zero hM a).symm.trans (pathGraph_reachable_zero hM b)⟩

lemma pathGraph_first_edge_of_max {M : ℕ} {v : Fin M} (c : (pathGraph M).Walk v v)
    (hlen : 0 < c.edges.length) (hc_max : ∀ x ∈ c.support, x.val ≤ v.val) :
    ∃ u : Fin M, u.val + 1 = v.val ∧ c.edges[0]'hlen = s(v, u) := by
  cases c with
  | nil => simp at hlen
  | @cons _ u _ hadj p =>
    have hu_le : u.val ≤ v.val := hc_max u (List.mem_cons_of_mem _ p.start_mem_support)
    have hu_eq : u.val + 1 = v.val := by rcases hadj with h | h <;> omega
    exact ⟨u, hu_eq, rfl⟩

lemma pathGraph_isTree {M : ℕ} (hM : 0 < M) : (pathGraph M).IsTree := by
  refine ⟨pathGraph_connected hM, ?_⟩
  intro v₀ w hw
  have hne : w.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr w.start_mem_support⟩
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image w.support.toFinset Fin.val hne
  have hv : v ∈ w.support := List.mem_toFinset.mp hv_mem
  let c : (pathGraph M).Walk v v := w.rotate v hv
  have hc : c.IsCycle := hw.rotate hv
  have hc_max : ∀ x ∈ c.support, x.val ≤ v.val := by
    intro x hx
    have hx' : x ∈ w.support := (SimpleGraph.Walk.mem_support_rotate_iff w v hv).mp hx
    exact hv_max x (List.mem_toFinset.mpr hx')
  have hlen : 3 ≤ c.edges.length := by
    rw [SimpleGraph.Walk.length_edges]
    exact hc.three_le_length
  obtain ⟨u₁, hu1, he1⟩ := pathGraph_first_edge_of_max c (by omega) hc_max
  have hrev_edges : c.reverse.edges = c.edges.reverse := SimpleGraph.Walk.edges_reverse c
  have hrev_len : 0 < c.reverse.edges.length := by rw [hrev_edges, List.length_reverse]; omega
  have hrev_max : ∀ x ∈ c.reverse.support, x.val ≤ v.val := by
    intro x hx
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact hc_max x hx
  obtain ⟨u₂, hu2, he2⟩ := pathGraph_first_edge_of_max c.reverse hrev_len hrev_max
  have hu12 : u₁ = u₂ := Fin.ext (by omega)
  have he2' : c.edges[c.edges.length - 1]'(by omega) = s(v, u₂) := by
    rw [← he2]
    simp [hrev_edges, List.getElem_reverse]
  have heq : c.edges[0]'(by omega) = c.edges[c.edges.length - 1]'(by omega) := by
    rw [he1, he2', hu12]
  have hidx := (List.Nodup.getElem_inj_iff hc.edges_nodup).mp heq
  omega

/-- Even cycle graph `C_{2m}` on `Fin (2 * m)`. -/
def cycleGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % (2 * m) = v.val ∨ (v.val + 1) % (2 * m) = u.val)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Bags of a width-2 path decomposition of `C_{2m}`. -/
def cycleBag (m : ℕ) (hm : 2 ≤ m) (t : Fin (2 * m - 2)) : Finset (Fin (2 * m)) :=
  {⟨0, by omega⟩, ⟨t.val + 1, by omega⟩, ⟨t.val + 2, by omega⟩}

lemma cycleBag_card (m : ℕ) (hm : 2 ≤ m) (t : Fin (2 * m - 2)) :
    (cycleBag m hm t).card ≤ 2 + 1 := by
  dsimp [cycleBag]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

lemma cycleBag_cover (m : ℕ) (hm : 2 ≤ m) (v : Fin (2 * m)) :
    ∃ t : Fin (2 * m - 2), v ∈ cycleBag m hm t := by
  by_cases hv : v.val ≤ 2
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [cycleBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · refine ⟨⟨v.val - 2, by omega⟩, ?_⟩
    simp only [cycleBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

lemma cycleBag_edge (m : ℕ) (hm : 2 ≤ m) {u v : Fin (2 * m)} (h : (cycleGraph m).Adj u v) :
    ∃ t : Fin (2 * m - 2), u ∈ cycleBag m hm t ∧ v ∈ cycleBag m hm t := by
  have hstep : ∀ a b : Fin (2 * m), (a.val + 1) % (2 * m) = b.val →
      ∃ t : Fin (2 * m - 2), a ∈ cycleBag m hm t ∧ b ∈ cycleBag m hm t := by
    intro a b hab
    by_cases ha0 : a.val = 0
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;>
        simp only [cycleBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      · left; exact ha0
      · right; left
        have : b.val = 1 := by
          rw [← hab, ha0]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases ha_last : a.val = 2 * m - 1
      · refine ⟨⟨2 * m - 3, by omega⟩, ?_, ?_⟩ <;>
          simp only [cycleBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        · right; right; omega
        · left
          have : b.val = 0 := by
            rw [← hab, ha_last]
            have : 2 * m - 1 + 1 = 2 * m := by omega
            rw [this, Nat.mod_self]
          exact this
      · refine ⟨⟨a.val - 1, by omega⟩, ?_, ?_⟩ <;>
          simp only [cycleBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        · right; left; omega
        · right; right
          have : b.val = a.val + 1 := by
            rw [← hab]; exact Nat.mod_eq_of_lt (by omega)
          omega
  rcases h.2 with h1 | h2
  · exact hstep u v h1
  · obtain ⟨t, hb, ha⟩ := hstep v u h2
    exact ⟨t, ha, hb⟩

lemma cycleBag_connected (m : ℕ) (hm : 2 ≤ m) (v : Fin (2 * m)) :
    ((pathGraph (2 * m - 2)).induce {t | v ∈ cycleBag m hm t}).Connected := by
  have : Nonempty {t : Fin (2 * m - 2) | v ∈ cycleBag m hm t} := by
    obtain ⟨t, ht⟩ := cycleBag_cover m hm v
    exact ⟨⟨t, ht⟩⟩
  refine ⟨fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ => ?_⟩
  by_cases hv0 : v.val = 0
  · have hmem : ∀ k (hk : k < 2 * m - 2), v ∈ cycleBag m hm ⟨k, hk⟩ := fun k hk => by
      simp only [cycleBag, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      left; exact hv0
    have hreach0 : ∀ t : {t : Fin (2 * m - 2) | v ∈ cycleBag m hm t},
        ((pathGraph (2 * m - 2)).induce {t | v ∈ cycleBag m hm t}).Reachable
          ⟨⟨0, by omega⟩, hmem 0 (by omega)⟩ t := by
      rintro ⟨⟨k, hk⟩, htk⟩
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        have hk' : k < 2 * m - 2 := by omega
        have hadj : ((pathGraph (2 * m - 2)).induce {t | v ∈ cycleBag m hm t}).Adj
            ⟨⟨k, hk'⟩, hmem k hk'⟩ ⟨⟨k + 1, hk⟩, htk⟩ := Or.inl rfl
        exact (ih hk' (hmem k hk')).trans hadj.reachable
    exact (hreach0 ⟨t₁, ht₁⟩).symm.trans (hreach0 ⟨t₂, ht₂⟩)
  · have ht₁' := ht₁
    have ht₂' := ht₂
    simp only [Set.mem_ofPred_eq, cycleBag, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff] at ht₁' ht₂'
    have h1 : t₁.val + 1 = v.val ∨ t₁.val + 2 = v.val := by omega
    have h2 : t₂.val + 1 = v.val ∨ t₂.val + 2 = v.val := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have : t₁ = t₂ := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _
    · have hadj : ((pathGraph (2 * m - 2)).induce {t | v ∈ cycleBag m hm t}).Adj
          ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ := by
        show t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val
        right; omega
      exact hadj.reachable
    · have hadj : ((pathGraph (2 * m - 2)).induce {t | v ∈ cycleBag m hm t}).Adj
          ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ := by
        show t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val
        left; omega
      exact hadj.reachable
    · have : t₁ = t₂ := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _

/-- Forward walk of length `k` around `C_{2m}`. -/
lemma cycleGraph_walk_forward (m : ℕ) (hm : 2 ≤ m) (u : Fin (2 * m)) (k : ℕ) :
    ∃ w : (cycleGraph m).Walk u ⟨(u.val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩, w.length = k := by
  induction k with
  | zero =>
    have hEq : (⟨(u.val + 0) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = u := by
      ext; simp [Nat.mod_eq_of_lt u.isLt]
    rw [hEq]
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    let v₁ : Fin (2 * m) := ⟨(u.val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩
    let v₂ : Fin (2 * m) := ⟨(u.val + (k + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hmod : (v₁.val + 1) % (2 * m) = v₂.val := by
      dsimp [v₁, v₂]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hne : v₁ ≠ v₂ := by
      intro h
      have hv : v₁.val = v₂.val := congrArg Fin.val h
      rw [← hmod] at hv
      by_cases hlt : v₁.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have h2m : v₁.val + 1 = 2 * m := by omega
        rw [h2m, Nat.mod_self] at hv; omega
    have hadj : (cycleGraph m).Adj v₁ v₂ := ⟨hne, Or.inl hmod⟩
    exact ⟨w.concat hadj, by simp [hw]⟩

/-- Directed forward distance around `C_{2m}`. -/
def fwdDist (m : ℕ) (u v : Fin (2 * m)) : ℕ :=
  if u.val ≤ v.val then v.val - u.val else 2 * m + v.val - u.val

/-- Circular distance on `C_{2m}`. -/
def cycDist (m : ℕ) (u v : Fin (2 * m)) : ℕ :=
  min (fwdDist m u v) (fwdDist m v u)

lemma cycleGraph_walk_fwd (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m)) :
    ∃ w : (cycleGraph m).Walk u v, w.length = fwdDist m u v := by
  obtain ⟨w, hw⟩ := cycleGraph_walk_forward m hm u (fwdDist m u v)
  have heq : (⟨(u.val + fwdDist m u v) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = v := by
    ext
    dsimp [fwdDist]
    split_ifs with h
    · have : u.val + (v.val - u.val) = v.val := by omega
      rw [this, Nat.mod_eq_of_lt v.isLt]
    · have : u.val + (2 * m + v.val - u.val) = v.val + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  exact ⟨w.copy rfl heq, by simpa using hw⟩

lemma cycleGraph_reachable (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m)) :
    (cycleGraph m).Reachable u v := by
  obtain ⟨w, _⟩ := cycleGraph_walk_fwd m hm u v
  exact ⟨w⟩

lemma cycleGraph_dist_le_cycDist (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m)) :
    (cycleGraph m).dist u v ≤ cycDist m u v := by
  dsimp [cycDist]
  refine le_min ?_ ?_
  · obtain ⟨w, hw⟩ := cycleGraph_walk_fwd m hm u v
    exact hw ▸ (cycleGraph m).dist_le w
  · obtain ⟨w, hw⟩ := cycleGraph_walk_fwd m hm v u
    rw [SimpleGraph.dist_comm]
    exact hw ▸ (cycleGraph m).dist_le w

lemma cycDist_step (m : ℕ) (hm : 2 ≤ m) (u x y : Fin (2 * m)) (h : (cycleGraph m).Adj x y) :
    cycDist m u y ≤ cycDist m u x + 1 := by
  have hnext : ∀ a b : Fin (2 * m), (a.val + 1) % (2 * m) = b.val →
      cycDist m u b ≤ cycDist m u a + 1 ∧ cycDist m u a ≤ cycDist m u b + 1 := by
    intro a b hab
    have hba : b.val = a.val + 1 ∨ (a.val = 2 * m - 1 ∧ b.val = 0) := by
      by_cases hlt : a.val + 1 < 2 * m
      · left; rw [← hab, Nat.mod_eq_of_lt hlt]
      · right
        have ha : a.val = 2 * m - 1 := by omega
        have hb : b.val = 0 := by
          rw [← hab, ha]
          have : 2 * m - 1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self]
        exact ⟨ha, hb⟩
    dsimp only [cycDist, fwdDist]
    rcases hba with hb | ⟨ha, hb⟩ <;> split_ifs <;> omega
  rcases h.2 with h1 | h2
  · exact (hnext x y h1).1
  · exact (hnext y x h2).2

lemma cycDist_le_walk_length (m : ℕ) (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (w : (cycleGraph m).Walk u v) : cycDist m u v ≤ w.length := by
  induction w with
  | nil =>
    simp [cycDist, fwdDist]
  | @cons a b c hadj p ih =>
    have hstep : cycDist m c a ≤ cycDist m c b + 1 := cycDist_step m hm c b a hadj.symm
    have hsym1 : cycDist m a c = cycDist m c a := min_comm _ _
    have hsym2 : cycDist m b c = cycDist m c b := min_comm _ _
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma cycDist_le_dist (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m)) :
    cycDist m u v ≤ (cycleGraph m).dist u v := by
  obtain ⟨w, hw⟩ := (cycleGraph_reachable m hm u v).exists_walk_length_eq_dist
  exact hw ▸ cycDist_le_walk_length m hm w

lemma cycDist_eq_m_iff (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m)) :
    cycDist m u v ≤ m - 1 ↔ (u.val + m) % (2 * m) ≠ v.val := by
  dsimp only [cycDist, fwdDist]
  by_cases hu : u.val < m
  · have hmod : (u.val + m) % (2 * m) = u.val + m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hmod : (u.val + m) % (2 * m) = u.val - m := by
      have : u.val + m = (u.val - m) + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split_ifs <;> omega

/-- Choice of one vertex from each antipodal pair `{i, i + m}` in `C_{2m}`. -/
def cliqueOf (m : ℕ) (hm : 2 ≤ m) (f : Fin m → Bool) : Finset (Fin (2 * m)) :=
  Finset.univ.image (fun i : Fin m => if f i then ⟨i.val + m, by omega⟩ else ⟨i.val, by omega⟩)

lemma cliqueOf_injective (m : ℕ) (hm : 2 ≤ m) : Function.Injective (cliqueOf m hm) := by
  intro f g hfg
  funext i
  have hmem : ∀ h : Fin m → Bool, (⟨i.val, by omega⟩ : Fin (2 * m)) ∈ cliqueOf m hm h ↔ h i = false := by
    intro h
    simp only [cliqueOf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hhj
      · have : j.val + m = i.val := congrArg (fun x : Fin (2 * m) => x.val) hj
        omega
      · have hval : j.val = i.val := congrArg (fun x : Fin (2 * m) => x.val) hj
        have hij : j = i := Fin.ext hval
        subst hij
        exact Bool.eq_false_iff.mpr hhj
    · intro hi
      exact ⟨i, by simp [hi]⟩
  have hiff : f i = false ↔ g i = false := by
    rw [← hmem f, ← hmem g, hfg]
  cases hf : f i <;> cases hg : g i <;> simp_all

lemma sq_le_two_pow : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk4 : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; norm_num
    · have hih := ih (by omega)
      have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by omega
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ']

lemma exists_two_pow_gt_poly (C d : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ C * (2 * m + 1) ^ d < 2 ^ m := by
  let k := max 4 (max (C + 1) (2 * (d + 1) + 1))
  have hk4 : 4 ≤ k := le_max_left _ _
  have hkC : C + 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkd : 2 * (d + 1) + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hksq : k ^ 2 ≤ 2 ^ k := sq_le_two_pow k hk4
  let m := (d + 1) * k
  refine ⟨m, by dsimp [m]; nlinarith, ?_⟩
  have hC_lt : C < 2 ^ k := by nlinarith
  have hbase : 2 * m + 1 ≤ 2 ^ k := by
    have : 2 * m + 1 ≤ k ^ 2 := by dsimp [m]; nlinarith
    exact this.trans hksq
  have hpow : (2 * m + 1) ^ d ≤ (2 ^ k) ^ d := Nat.pow_le_pow_left hbase d
  have hpos : 0 < (2 ^ k) ^ d := by positivity
  calc C * (2 * m + 1) ^ d ≤ C * (2 ^ k) ^ d := Nat.mul_le_mul_left C hpow
    _ < 2 ^ k * (2 ^ k) ^ d := Nat.mul_lt_mul_of_pos_right hC_lt hpos
    _ = (2 ^ k) ^ (d + 1) := (pow_succ' (2 ^ k) d).symm
    _ = 2 ^ (k * (d + 1)) := (pow_mul 2 k (d + 1)).symm
    _ = 2 ^ m := by dsimp [m]; rw [Nat.mul_comm]

end OMA.P448118

open OMA.P448118 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448118.main) := by
  intro hmain
  obtain ⟨C, d, _, hbound⟩ := hmain 2
  obtain ⟨m, hm, hgt⟩ := exists_two_pow_gt_poly C d
  have htw : (∃ (M : ℕ) (T : SimpleGraph (Fin M)) (bag : Fin M → Finset (Fin (2 * m))),
      T.IsTree ∧
      (∀ t, (bag t).card ≤ 2 + 1) ∧
      (∀ v, ∃ t, v ∈ bag t) ∧
      (∀ u v, (cycleGraph m).Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
      (∀ v, (T.induce {t | v ∈ bag t}).Connected)) :=
    ⟨2 * m - 2, pathGraph (2 * m - 2), cycleBag m hm,
      pathGraph_isTree (by omega),
      cycleBag_card m hm,
      cycleBag_cover m hm,
      fun _ _ hadj => cycleBag_edge m hm hadj,
      cycleBag_connected m hm⟩
  have hcard_le := hbound (2 * m) (cycleGraph m) htw (m - 1)
  have hrange_card : (Set.range (cliqueOf m hm)).ncard = 2 ^ m := by
    rw [Set.ncard_range_of_injective (cliqueOf_injective m hm)]
    simp [Nat.card_eq_fintype_card]
  have h2m_le : 2 ^ m ≤ C * (2 * m + 1) ^ d := by
    refine le_trans ?_ hcard_le
    rw [← hrange_card]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨f, rfl⟩
    have hclique : ∀ u ∈ (cliqueOf m hm f : Set (Fin (2 * m))),
        ∀ v ∈ (cliqueOf m hm f : Set (Fin (2 * m))), u ≠ v →
          u ≠ v ∧ (cycleGraph m).Reachable u v ∧ (cycleGraph m).dist u v ≤ m - 1 := by
      intro u hu v hv huv
      refine ⟨huv, cycleGraph_reachable m hm u v, ?_⟩
      refine (cycleGraph_dist_le_cycDist m hm u v).trans ?_
      rw [cycDist_eq_m_iff m hm u v]
      simp only [Finset.mem_coe, cliqueOf, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      intro hanti
      split_ifs at hanti huv with hfi hfj hfj
      · dsimp only at hanti
        have hmod : (i.val + m + m) % (2 * m) = i.val := by
          have : i.val + m + m = i.val + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hanti
        omega
      · dsimp only at hanti
        have hmod : (i.val + m + m) % (2 * m) = i.val := by
          have : i.val + m + m = i.val + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hanti
        have hij : i = j := Fin.ext hanti
        subst hij
        exact absurd hfi hfj
      · dsimp only at hanti
        have hmod : (i.val + m) % (2 * m) = i.val + m := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hanti
        have hij : i = j := Fin.ext (by omega)
        subst hij
        exact absurd hfj hfi
      · dsimp only at hanti
        have hmod : (i.val + m) % (2 * m) = i.val + m := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hanti
        omega
    refine ⟨hclique, ?_⟩
    intro t hst ht
    apply Finset.Subset.antisymm _ hst
    intro x hx
    let i : Fin m := ⟨x.val % m, Nat.mod_lt _ (by omega)⟩
    let y : Fin (2 * m) := if f i then ⟨i.val + m, by omega⟩ else ⟨i.val, by omega⟩
    have hy_mem : y ∈ cliqueOf m hm f := by
      simp only [cliqueOf, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
    by_cases hxy : x = y
    · exact hxy ▸ hy_mem
    · exfalso
      have hadj := ht hx (hst hy_mem) hxy
      have hdist_le : cycDist m x y ≤ m - 1 := (cycDist_le_dist m hm x y).trans hadj.2.2
      rw [cycDist_eq_m_iff m hm x y] at hdist_le
      apply hdist_le
      have hy_val : y.val = if f i = true then i.val + m else i.val := by
        dsimp only [y]; split_ifs <;> rfl
      have hi_val : i.val = x.val % m := rfl
      have hxy_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      by_cases hxm : x.val < m
      · have hmod : x.val % m = x.val := Nat.mod_eq_of_lt hxm
        have hmod2 : (x.val + m) % (2 * m) = x.val + m := Nat.mod_eq_of_lt (by omega)
        split_ifs at hy_val <;> omega
      · have hmod : x.val % m = x.val - m := by
          have : x.val = (x.val - m) + m := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (x.val + m) % (2 * m) = x.val - m := by
          have : x.val + m = (x.val - m) + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        split_ifs at hy_val <;> omega
  omega
