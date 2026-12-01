import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R1

-- Reduction Kourovka.1.40.kourovka_1_40.R1.H2.R1 of step Kourovka.1.40.kourovka_1_40.R1.H2
-- Credit: @LoudCiccio

open Kourovka.«1.40»

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R1

/-- Iteration reaches the intersection of the normal factors. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal → K.Normal →
    IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
    ∀ x y : G, ∃ n : ℕ, engelCommutator x y n ∈ H ⊓ K

/-- Inside the intersection, iteration by an ambient element terminates. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal → K.Normal →
    IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ → ¬ H ⊓ K ≤ Subgroup.center G →
    ∀ z ∈ H ⊓ K, ∀ y : G, ∃ m : ℕ, engelCommutator z y m = 1

private theorem iterate_add {G : Type} [Group G] (x y : G) (n m : ℕ) :
    engelCommutator x y (n + m) = engelCommutator (engelCommutator x y n) y m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Nat.add_succ, engelCommutator, ih]

theorem main : H1 → H2 → OMA.R_Kourovka_1_40_kourovka_1_40_R1.H2 := by
  intro enter finish G inst H K hH hK eH eK htop hcenter y x
  obtain ⟨n, hn⟩ := enter G H K hH hK eH eK htop x y
  obtain ⟨m, hm⟩ := finish G H K hH hK eH eK htop hcenter _ hn y
  exact ⟨n + m, (iterate_add x y n m).trans hm⟩

end OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R1
