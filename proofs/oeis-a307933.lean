import OMAStatements.S_oeis_a307933
import Mathlib

/-!
Proof of Barker's conjectures for A307933 (work in progress, local only).

Plan: every directed Hamiltonian path is a translate of one starting at 0, so the number of
directed Hamiltonian paths of the n-antiprism graph is 2n * e n, where e n counts those starting at
0. The combinatorial core is that e satisfies e k = e (k-1) + 2 e (k-2) + e (k-3) + 12 k - 16 for
k ≥ 6, with e 3 = 40, e 4 = 102, e 5 = 240. The rest is algebra, proved below.
-/

namespace OMA.S_oeis_a307933

open PowerSeries SimpleGraph

def stepZ (m : ℕ) : Fin 4 → ZMod m := ![1, 2, -1, -2]
def Seqs (m : ℕ) := {d : Fin (m-1) → Fin 4 // Function.Injective (Fin.partialSum (fun j => stepZ m (d j)))}
noncomputable def c (m : ℕ) : ℕ := Nat.card (Seqs m)

theorem zmod_ne (n : ℕ) (hn : 3 ≤ n) :
    (1 : ZMod (2*n)) ≠ 0 ∧ (2 : ZMod (2*n)) ≠ 0 ∧ (3 : ZMod (2*n)) ≠ 0 ∧ (4 : ZMod (2*n)) ≠ 0 := by
  have key : ∀ j : ℕ, 0 < j → j < 2*n → (j : ZMod (2*n)) ≠ 0 := by
    intro j hj0 hj h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hj0 h) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast key 1 (by omega) (by omega)
  · exact_mod_cast key 2 (by omega) (by omega)
  · exact_mod_cast key 3 (by omega) (by omega)
  · exact_mod_cast key 4 (by omega) (by omega)

theorem stepZ_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (stepZ (2*n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := zmod_ne n hn
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [stepZ] at h ⊢ <;>
    first
    | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)
    | exact h2 (by linear_combination h) | exact h2 (by linear_combination -h)
    | exact h3 (by linear_combination h) | exact h3 (by linear_combination -h)
    | exact h4 (by linear_combination h) | exact h4 (by linear_combination -h)

theorem stepZ_ne_zero (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) : stepZ (2*n) k ≠ 0 := by
  obtain ⟨h1, h2, -, -⟩ := zmod_ne n hn
  fin_cases k <;> simp [stepZ, h1, h2]

theorem adj_iff (n : ℕ) (hn : 3 ≤ n) (a b : ZMod (2*n)) :
    (antiprism n).Adj a b ↔ ∃ k, b - a = stepZ (2*n) k := by
  simp only [antiprism, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact ⟨2, by simp [stepZ]; linear_combination -h⟩
    · exact ⟨3, by simp [stepZ]; linear_combination -h⟩
    · exact ⟨0, by simp [stepZ]; linear_combination h⟩
    · exact ⟨1, by simp [stepZ]; linear_combination h⟩
  · rintro ⟨k, hk⟩
    refine ⟨fun hab => stepZ_ne_zero n hn k (by rw [← hk, hab, sub_self]), ?_⟩
    fin_cases k <;> simp [stepZ] at hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
    · exact Or.inl (Or.inl (by linear_combination -hk))
    · exact Or.inl (Or.inr (by linear_combination -hk))

/-- Lists that are supports of Hamiltonian paths. -/
def hamLists (n : ℕ) : Set (List (ZMod (2 * n))) :=
  {l | l ≠ [] ∧ l.IsChain (antiprism n).Adj ∧ ∀ x, l.count x = 1}

theorem hamPaths_ncard_eq_lists (n : ℕ) : (hamPaths n).ncard = (hamLists n).ncard := by
  classical
  refine Set.ncard_congr (fun p _ => p.2.2.support) ?_ ?_ ?_
  · rintro ⟨u, v, w⟩ hp
    exact ⟨w.support_ne_nil, w.isChain_adj_support, hp⟩
  · rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ _ _ h
    simp only at h
    have hu : u = u' := by
      have h1 := w.head_support; have h2 := w'.head_support
      rw [← h1, ← h2]; simp [h]
    subst hu
    have hv : v = v' := by
      have h1 := w.getLast_support; have h2 := w'.getLast_support
      rw [← h1, ← h2]; simp [h]
    subst hv
    rw [Walk.ext_support h]
  · rintro l ⟨hne, hc, hcount⟩
    refine ⟨⟨l.head hne, l.getLast hne, Walk.ofSupport l hne hc⟩, ?_, ?_⟩
    · show (Walk.ofSupport l hne hc).IsHamiltonian
      intro x; rw [Walk.support_ofSupport]; exact hcount x
    · exact Walk.support_ofSupport hne hc


/-- The list of vertices of the walk starting at `x.1` with steps `x.2`. -/
def psi (n : ℕ) (x : ZMod (2*n) × Seqs (2*n)) : List (ZMod (2*n)) :=
  List.ofFn (fun i : Fin (2*n-1+1) => x.1 + Fin.partialSum (fun j => stepZ (2*n) (x.2.1 j)) i)

/-- The step code of a difference. -/
def code {m : ℕ} (z : ZMod m) : Fin 4 := if z = 1 then 0 else if z = 2 then 1 else if z = -1 then 2 else 3

theorem stepZ_code (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) : code (stepZ (2*n) k) = k := by
  have hi := stepZ_injective n hn
  fin_cases k
  · simp [code, stepZ]
  · have : (2 : ZMod (2*n)) ≠ 1 := fun h => by
      have := hi (a₁ := 1) (a₂ := 0) (by simpa [stepZ] using h); simp at this
    simp [code, stepZ, this]
  · have e1 : (-1 : ZMod (2*n)) ≠ 1 := fun h => by
      have := hi (a₁ := 2) (a₂ := 0) (by simpa [stepZ] using h); simp at this
    have e2 : (-1 : ZMod (2*n)) ≠ 2 := fun h => by
      have := hi (a₁ := 2) (a₂ := 1) (by simpa [stepZ] using h); simp at this
    simp [code, stepZ, e1, e2]
  · have e1 : (-2 : ZMod (2*n)) ≠ 1 := fun h => by
      have := hi (a₁ := 3) (a₂ := 0) (by simpa [stepZ] using h); simp at this
    have e2 : (-2 : ZMod (2*n)) ≠ 2 := fun h => by
      have := hi (a₁ := 3) (a₂ := 1) (by simpa [stepZ] using h); simp at this
    have e3 : (-2 : ZMod (2*n)) ≠ -1 := fun h => by
      have := hi (a₁ := 3) (a₂ := 2) (by simpa [stepZ] using h); simp at this
    simp [code, stepZ, e1, e2, e3]

theorem hamLists_ncard (n : ℕ) (hn : 3 ≤ n) : (hamLists n).ncard = 2*n * c (2*n) := by
  have : NeZero (2*n) := ⟨by omega⟩
  have hcard : Nat.card (ZMod (2*n) × Seqs (2*n)) = 2*n * c (2*n) := by
    rw [Nat.card_prod, Nat.card_zmod]; rfl
  rw [← hcard, ← Set.ncard_univ (ZMod (2*n) × Seqs (2*n))]
  symm
  refine Set.ncard_congr (fun x _ => psi n x) ?_ ?_ ?_
  · rintro ⟨u, d, hd⟩ -
    set f := fun i : Fin (2*n-1+1) => u + Fin.partialSum (fun j => stepZ (2*n) (d j)) i with hf
    have finj : Function.Injective f := fun i i' h => hd (add_left_cancel h)
    have fsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, by simp [ZMod.card]; omega⟩).2
    refine ⟨?_, ?_, ?_⟩
    · rw [psi, Ne, List.ofFn_eq_nil_iff]; omega
    · rw [psi, List.isChain_ofFn]
      intro i hi
      rw [adj_iff n hn]
      refine ⟨d ⟨i, by omega⟩, ?_⟩
      have := Fin.partialSum_succ (fun j => stepZ (2*n) (d j)) ⟨i, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      rw [this]; ring
    · intro x
      apply List.count_eq_one_of_mem (List.nodup_ofFn.2 finj)
      rw [List.mem_ofFn]; exact fsurj x
  · rintro ⟨u, d, hd⟩ ⟨u', d', hd'⟩ - - h
    have h' := List.ofFn_injective h
    have hu : u = u' := by simpa using congrFun h' 0
    subst hu
    have hps : ∀ i, Fin.partialSum (fun j => stepZ (2*n) (d j)) i =
        Fin.partialSum (fun j => stepZ (2*n) (d' j)) i := fun i => add_left_cancel (congrFun h' i)
    have hdd : d = d' := by
      funext j
      have e1 := hps j.succ; have e0 := hps j.castSucc
      rw [Fin.partialSum_succ, Fin.partialSum_succ, e0] at e1
      exact stepZ_injective n hn (add_left_cancel e1)
    subst hdd; rfl
  · rintro l ⟨hne, hc, hcount⟩
    have hnd : l.Nodup := List.nodup_iff_count_eq_one.2 (fun x _ => hcount x)
    have hmem : ∀ x, x ∈ l := fun x => List.count_pos_iff.1 (by rw [hcount x]; norm_num)
    have hlen : l.length = 2*n-1+1 := by
      have := List.toFinset_card_of_nodup hnd
      rw [show l.toFinset = Finset.univ from Finset.eq_univ_of_forall
        (fun x => List.mem_toFinset.2 (hmem x)), Finset.card_univ, ZMod.card] at this
      omega
    let d : Fin (2*n-1) → Fin 4 := fun j => code (l[j.val+1]'(by omega) - l[j.val]'(by omega))
    have key : ∀ i : Fin (2*n-1+1),
        l[0]'(by omega) + Fin.partialSum (fun j => stepZ (2*n) (d j)) i = l[i.val]'(by omega) := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ j ih =>
        rw [Fin.partialSum_succ, ← add_assoc, ih]
        have hadj := (List.isChain_iff_getElem.1 hc) j.val (by omega)
        obtain ⟨k, hk⟩ := (adj_iff n hn _ _).1 hadj
        simp only [d, Fin.val_castSucc, Fin.val_succ]
        rw [hk, stepZ_code n hn, ← hk]; ring
    have hdinj : Function.Injective (Fin.partialSum (fun j => stepZ (2*n) (d j))) := by
      intro i i' h
      have hl : l[i.val]'(by omega) = l[i'.val]'(by omega) := by rw [← key i, ← key i', h]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hl)
    refine ⟨⟨l[0]'(by omega), d, hdinj⟩, Set.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [psi, hlen])
    intro i h1 h2
    simp only [psi, List.getElem_ofFn]
    exact key ⟨i, by simpa [psi] using h1⟩

theorem bridge (n : ℕ) (hn : 3 ≤ n) : (hamPaths n).ncard = 2 * n * c (2*n) := by
  rw [hamPaths_ncard_eq_lists, hamLists_ncard n hn]


/-- Hamiltonian paths of the n-antiprism graph starting at a fixed vertex (by the combinatorial core). -/
def e : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 40
  | 4 => 102
  | 5 => 240
  | (k + 6) => e (k + 5) + 2 * e (k + 4) + e (k + 3) + 12 * (k + 6) - 16

theorem e_rec (k : ℕ) (hk : 6 ≤ k) :
    (e k : ℤ) = e (k-1) + 2 * e (k-2) + e (k-3) + 12 * k - 16 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega, show j + 6 - 3 = j + 3 by omega]
  simp only [e]
  push_cast
  omega

/-- The counting lemma (OPEN GAP): Hamiltonian paths from 0 in C_{2k}(1,2) number e k. -/
theorem c_even (k : ℕ) (hk : 3 ≤ k) : c (2 * k) = e k := by
  sorry

theorem hamPaths_ncard (n : ℕ) (hn : 3 ≤ n) : (hamPaths n).ncard = 2 * n * e n := by
  rw [bridge n hn, c_even n hn]

theorem a_eq (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = n * e n := by
  have h := hamPaths_ncard n hn
  unfold a
  rw [h, show 2 * n * e n = 2 * (n * e n) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; ring

theorem e_shift (e : ℕ → ℤ)
    (hE : ∀ k, 6 ≤ k → e k = e (k-1) + 2*e (k-2) + e (k-3) + 12*k - 16) :
    ∀ k : ℕ, e (k+6) = e (k+5) + 2*e (k+4) + e (k+3) + 12*((k:ℤ)+6) - 16 := by
  intro k
  have h := hE (k+6) (by omega)
  rw [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega, show k+6-3 = k+3 by omega] at h
  rw [h]; push_cast; ring

theorem barker_rec (a : ℕ → ℕ) (e : ℕ → ℤ) (ha : ∀ n, 3 ≤ n → (a n : ℤ) = n * e n)
    (hE : ∀ k, 6 ≤ k → e k = e (k-1) + 2*e (k-2) + e (k-3) + 12*k - 16) :
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 12 := ⟨n - 12, by omega⟩
  have hs := e_shift e hE
  rw [show N+12-1 = N+11 by omega, show N+12-2 = N+10 by omega, show N+12-3 = N+9 by omega,
    show N+12-4 = N+8 by omega, show N+12-5 = N+7 by omega, show N+12-6 = N+6 by omega,
    show N+12-7 = N+5 by omega, show N+12-8 = N+4 by omega, show N+12-9 = N+3 by omega]
  rw [ha (N+12) (by omega), ha (N+11) (by omega), ha (N+10) (by omega), ha (N+9) (by omega),
    ha (N+8) (by omega), ha (N+7) (by omega), ha (N+6) (by omega), ha (N+5) (by omega),
    ha (N+4) (by omega), ha (N+3) (by omega)]
  have h9 := hs (N+6); have h8 := hs (N+5); have h7 := hs (N+4); have h6 := hs (N+3)
  have h5 := hs (N+2); have h4 := hs (N+1); have h3 := hs N
  simp only [show N+6+6 = N+12 by omega, show N+6+5 = N+11 by omega, show N+6+4 = N+10 by omega,
    show N+6+3 = N+9 by omega, show N+5+6 = N+11 by omega, show N+5+5 = N+10 by omega,
    show N+5+4 = N+9 by omega, show N+5+3 = N+8 by omega, show N+4+6 = N+10 by omega,
    show N+4+5 = N+9 by omega, show N+4+4 = N+8 by omega, show N+4+3 = N+7 by omega,
    show N+3+6 = N+9 by omega, show N+3+5 = N+8 by omega, show N+3+4 = N+7 by omega,
    show N+3+3 = N+6 by omega, show N+2+6 = N+8 by omega, show N+2+5 = N+7 by omega,
    show N+2+4 = N+6 by omega, show N+2+3 = N+5 by omega, show N+1+6 = N+7 by omega,
    show N+1+5 = N+6 by omega, show N+1+4 = N+5 by omega, show N+1+3 = N+4 by omega] at *
  push_cast at *
  linear_combination ((N:ℤ) + 12) * h9 + (-4*(N:ℤ) - 43) * h8 + (4*(N:ℤ) + 41) * h7 + ((N:ℤ) + 3) * h6
    + (-2*((N:ℤ) + 7)) * h5 + (-(N:ℤ) - 2) * h4 + ((N:ℤ) + 3) * h3

theorem gf_test (A : PowerSeries ℚ) :
    A * ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      C (1:ℚ) * A + C (-5:ℚ) * (A * X^1) + C (6:ℚ) * (A * X^2) + C (4:ℚ) * (A * X^3)
      + C (-7:ℚ) * (A * X^4) + C (-5:ℚ) * (A * X^5) + C (5:ℚ) * (A * X^6) + C (3:ℚ) * (A * X^7)
      + C (-1:ℚ) * (A * X^8) + C (-1:ℚ) * (A * X^9) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

theorem num_test :
    (2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) : PowerSeries ℚ) =
      C (120:ℚ) * X^3 + C (-192:ℚ) * X^4 + C (-120:ℚ) * X^5 + C (168:ℚ) * X^6 + C (122:ℚ) * X^7
      + C (-146:ℚ) * X^8 + C (-82:ℚ) * X^9 + C (30:ℚ) * X^10 + C (28:ℚ) * X^11 := by
  simp only [map_neg, map_ofNat]
  ring


theorem barker_gf (a : ℕ → ℕ)
    (hrec : ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9))
    (h3 : a 3 = 120) (h4 : a 4 = 408) (h5 : a 5 = 1200) (h6 : a 6 = 3240) (h7 : a 7 = 8330)
    (h8 : a 8 = 20720) (h9 : a 9 = 50418) (h10 : a 10 = 120760) (h11 : a 11 = 285846) :
    (PowerSeries.mk fun n => if 3 ≤ n then (a n : ℚ) else 0) *
        ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) := by
  rw [gf_test, num_test]
  ext k
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 12
  · interval_cases k <;> simp [h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · push Not at hk
    have hr := congrArg (Int.cast : ℤ → ℚ) (hrec k (by omega))
    push_cast at hr
    simp only [coeff_C, Nat.sub_eq_zero_iff_le, (by omega : 1 ≤ k), (by omega : 2 ≤ k), (by omega : 3 ≤ k), (by omega : 4 ≤ k),
      (by omega : 5 ≤ k), (by omega : 6 ≤ k), (by omega : 7 ≤ k), (by omega : 8 ≤ k), (by omega : 9 ≤ k),
      (by omega : 10 ≤ k), (by omega : 11 ≤ k),
      (by omega : 3 ≤ k - 1), (by omega : 3 ≤ k - 2), (by omega : 3 ≤ k - 3), (by omega : 3 ≤ k - 4),
      (by omega : 3 ≤ k - 5), (by omega : 3 ≤ k - 6), (by omega : 3 ≤ k - 7), (by omega : 3 ≤ k - 8),
      (by omega : 3 ≤ k - 9), (by omega : ¬ k ≤ 3), (by omega : ¬ k ≤ 4), (by omega : ¬ k ≤ 5),
      (by omega : ¬ k ≤ 6), (by omega : ¬ k ≤ 7), (by omega : ¬ k ≤ 8), (by omega : ¬ k ≤ 9),
      (by omega : ¬ k ≤ 10), (by omega : ¬ k ≤ 11), if_true, if_false]
    split_ifs <;> first | omega | linarith

theorem a_vals : a 3 = 120 ∧ a 4 = 408 ∧ a 5 = 1200 ∧ a 6 = 3240 ∧ a 7 = 8330 ∧ a 8 = 20720 ∧
    a 9 = 50418 ∧ a 10 = 120760 ∧ a 11 = 285846 := by
  have v : ∀ n, 3 ≤ n → a n = n * e n := fun n hn => by exact_mod_cast a_eq n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [v _ (by norm_num)]; simp [e])

end OMA.S_oeis_a307933

open OMA.S_oeis_a307933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307933.main := by
  have hrec := barker_rec a (fun n => (e n : ℤ)) a_eq e_rec
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := a_vals
  exact ⟨barker_gf a hrec h3 h4 h5 h6 h7 h8 h9 h10 h11, hrec⟩
