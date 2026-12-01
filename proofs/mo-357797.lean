import OMAStatements.S_mo_357797
import Mathlib

namespace OMA.P_mo_357797

theorem key {X : Type} [MetricSpace X] (F : ℕ → X → X) (f : X → X)
    (hφ : ∀ φ : X → ℝ, UniformContinuous φ →
        TendstoUniformly (fun n => φ ∘ F n) (φ ∘ f) Filter.atTop)
    (q : X) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in Filter.atTop, ∀ y, |dist (f y) q - dist (F n y) q| < c := by
  have h := hφ (fun y => dist y q) (uniformContinuous_id.dist uniformContinuous_const)
  rw [Metric.tendstoUniformly_iff] at h
  filter_upwards [h c hc] with n hn y
  have := hn y
  simpa [Real.dist_eq] using this

end OMA.P_mo_357797

open OMA.P_mo_357797 in
theorem OMA.solution : type_of% @OMA.S_mo_357797.main := by
  intro X _ F f _ hφ
  rw [Metric.tendstoUniformly_iff]
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hfr⟩ := hne
  have hfreq : ∀ m, ∃ n ≥ m, ∃ x, ε ≤ dist (f x) (F n x) := Filter.frequently_atTop.mp hfr
  obtain ⟨_, _, x0, _⟩ := hfreq 0
  have hx : ∀ n, ∃ x, (∃ x, ε ≤ dist (f x) (F n x)) → ε ≤ dist (f x) (F n x) := by
    intro n
    by_cases h : ∃ x, ε ≤ dist (f x) (F n x)
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨x0, fun h' => absurd h' h⟩
  choose x hx using hx
  set a : ℕ → X := fun n => f (x n) with ha
  set b : ℕ → X := fun n => F n (x n) with hb
  have hc : 0 < ε / 3 := by linarith
  have hR : ∀ m, ∃ g, ∀ n ≥ g, (∃ x, ε ≤ dist (f x) (F n x)) →
      ε / 3 ≤ dist (b n) (a m) ∧ ε / 3 ≤ dist (a n) (b m) := by
    intro m
    obtain ⟨g, hg⟩ := Filter.eventually_atTop.mp
      ((key F f hφ (a m) hc).and (key F f hφ (b m) hc))
    refine ⟨g, fun n hn hN => ?_⟩
    have hd := hx n hN
    obtain ⟨h1, h2⟩ := hg n hn
    have k1 := h1 (x n)
    have k2 := h2 (x n)
    have t1 := dist_triangle (a n) (a m) (b n)
    have t2 := dist_triangle (b n) (b m) (a n)
    rw [abs_lt] at k1 k2
    have e2 : dist (b n) (a n) = dist (a n) (b n) := dist_comm _ _
    have e3 : dist (a m) (b n) = dist (b n) (a m) := dist_comm _ _
    have e4 : dist (b m) (a n) = dist (a n) (b m) := dist_comm _ _
    change ε ≤ dist (a n) (b n) at hd
    change -(ε / 3) < dist (a n) (a m) - dist (b n) (a m) ∧
      dist (a n) (a m) - dist (b n) (a m) < ε / 3 at k1
    change -(ε / 3) < dist (a n) (b m) - dist (b n) (b m) ∧
      dist (a n) (b m) - dist (b n) (b m) < ε / 3 at k2
    constructor
    · by_contra hlt
      push Not at hlt
      linarith [k1.2]
    · by_contra hlt
      push Not at hlt
      linarith [k2.1]
  choose g hg using hR
  let G : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup g
  have hG : ∀ i m, i ≤ m → g i ≤ G m := fun i m him =>
    Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
  have hstep : ∀ p, ∃ n ≥ max (G p) (p + 1), ∃ x, ε ≤ dist (f x) (F n x) :=
    fun p => hfreq _
  choose step hstep1 hstep2 using hstep
  let s : ℕ → ℕ := fun k => step^[k + 1] 0
  have hs_succ : ∀ k, s (k + 1) = step (s k) := by
    intro k
    show step^[k + 1 + 1] 0 = step (step^[k + 1] 0)
    rw [Function.iterate_succ_apply']
  have hsN : ∀ k, ∃ x, ε ≤ dist (f x) (F (s k) x) := by
    intro k
    show ∃ x, ε ≤ dist (f x) (F (step^[k + 1] 0) x)
    rw [Function.iterate_succ_apply']
    exact hstep2 _
  have hsmono : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hs_succ]
    have := hstep1 (s k)
    omega
  have hsR : ∀ j k, j < k → ε / 3 ≤ dist (b (s k)) (a (s j)) ∧
      ε / 3 ≤ dist (a (s k)) (b (s j)) := by
    intro j k hjk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    apply hg (s j) (s (k' + 1)) _ (hsN _)
    rw [hs_succ]
    have h1 := hstep1 (s k')
    have h2 : g (s j) ≤ G (s k') := hG _ _ (hsmono.monotone (by omega))
    omega
  set A : Set X := Set.range (fun k => a (s k)) with hA
  have hu := hφ (fun y => Metric.infDist y A) (Metric.lipschitz_infDist_pt A).uniformContinuous
  rw [Metric.tendstoUniformly_iff] at hu
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hu (ε / 3) hc)
  have hk : M ≤ s M := hsmono.id_le M
  have hle := hM (s M) hk (x (s M))
  have h0 : Metric.infDist (a (s M)) A = 0 := Metric.infDist_zero_of_mem ⟨M, rfl⟩
  have hne : A.Nonempty := ⟨a (s M), M, rfl⟩
  have hb : ε / 3 ≤ Metric.infDist (b (s M)) A := by
    rw [Metric.le_infDist hne]
    rintro y ⟨j, rfl⟩
    rcases lt_trichotomy j M with h | h | h
    · exact (hsR j M h).1
    · subst h
      have := hx (s j) (hsN j)
      change ε ≤ dist (a (s j)) (b (s j)) at this
      rw [dist_comm]
      linarith
    · rw [dist_comm]
      exact (hsR M j h).2
  change dist (Metric.infDist (a (s M)) A) (Metric.infDist (b (s M)) A) < ε / 3 at hle
  rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Metric.infDist_nonneg] at hle
  linarith
