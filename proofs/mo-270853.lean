import OMAStatements.S_mo_270853
import Mathlib
open OMA.S_mo_270853
 theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  classical
  intro m n inst hmn a ha b
  have solves (hb : ∀ i j, node a i = node a j → b i = b j) (t : Fin (n+1) → ℂ) : row a (answer a b t) = b := by
    funext j
    let p := correction a b t
    have hd : p.natDegree < n+1 := by
      by_cases hz : p = 0
      · simp [hz]
      apply (Polynomial.natDegree_lt_iff_degree_lt hz).2
      have h := Lagrange.degree_interpolate_lt (s := Finset.univ.image (node a)) (v := id) (fun z => b (Function.invFun (node a) z) - row a t (Function.invFun (node a) z)) (Set.injOn_id _)
      apply lt_trans h
      exact_mod_cast (show (Finset.univ.image (node a)).card < n+1 by have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := node a); simp at this; omega)
    have he := Lagrange.eval_interpolate_at_node (s := Finset.univ.image (node a)) (v := id) (fun z => b (Function.invFun (node a) z) - row a t (Function.invFun (node a) z)) (Set.injOn_id _) (Finset.mem_image_of_mem (node a) (Finset.mem_univ j))
    change p.eval (node a j) = _ at he
    have hn : node a (Function.invFun (node a) (node a j)) = node a j := Function.apply_invFun_apply
    have hr : row a t (Function.invFun (node a) (node a j)) = row a t j := by simp [row, hn]
    change p.eval (node a j) = b (Function.invFun (node a) (node a j)) - row a t (Function.invFun (node a) (node a j)) at he
    rw [hb _ _ hn, hr] at he
    change (∑ k : Fin (n+1), (t k + p.coeff k) * node a j ^ (k : ℕ)) = b j
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * node a j ^ k), ← Polynomial.eval_eq_sum_range' hd, he]
    change row a t j + (b j - row a t j) = b j
    ring
  constructor
  · constructor
    · rintro ⟨x,rfl⟩ i j hij
      simp [row,hij]
    · intro hb
      exact ⟨_, solves hb 0⟩
  · intro hb
    ext x
    constructor
    · intro hx
      change row a x = b at hx
      refine ⟨x, ?_⟩
      funext k
      simp [answer, correction, hx]
    · rintro ⟨t,rfl⟩
      exact solves hb t
