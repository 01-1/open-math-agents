import OMAStatements.S_mo_346888
import Mathlib

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346888.main) := by
  classical
  intro h
  let f : ℕ → Set ℕ → ℕ := fun n a => if n ∈ a then 1 else 0
  have hb (a : Set ℕ) : TotallyBounded (Set.range (fun n => f n a)) := by
    apply Set.Finite.totallyBounded
    apply (Set.toFinite ({0, 1} : Set ℕ)).subset
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ a <;> simp [f, hn]
  obtain ⟨s, hs, g, hg⟩ := h (Set ℕ) ℕ f hb
  let a : Set ℕ := Set.range (fun k : ℕ => s (2*k))
  have he (k : ℕ) : s (2*k) ∈ a := ⟨k, rfl⟩
  have ho (k : ℕ) : s (2*k+1) ∉ a := by
    rintro ⟨j, hj⟩
    have := hs.injective hj
    omega
  have ht := (hg a) (IsOpen.mem_nhds (isOpen_discrete ({g a} : Set ℕ)) (by simp))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  have h₁ := hN (2*N) (by omega)
  have h₂ := hN (2*N+1) (by omega)
  change f (s (2*N)) a = g a at h₁
  change f (s (2*N+1)) a = g a at h₂
  simp [f, he] at h₁
  simp [f, ho] at h₂
  omega
