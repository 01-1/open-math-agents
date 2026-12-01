import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2

-- Step opg-subgroup-formed-by-elements-of-order-dividing-n.R2.H1: hypothesis H1 of reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R2
-- Credit: @jeroenwollaars
-- H1 := ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), (∀ a b : G, a * b = b * a) →     0 < n → n ∣ Fintype.card G → {x : G | x ^ n = 1}.ncard = n →     ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2.H1 := by
  intro G _ _ n hcomm _ _ _
  refine ⟨{
    carrier := {x : G | x ^ n = 1}
    one_mem' := one_pow n
    mul_mem' := fun {a b} ha hb => by
      change (a * b) ^ n = 1
      rw [(show Commute a b from hcomm a b).mul_pow, ha, hb, one_mul]
    inv_mem' := fun {a} ha => by
      change a⁻¹ ^ n = 1
      rw [inv_pow, ha, inv_one]
  }, fun _ => Iff.rfl⟩

