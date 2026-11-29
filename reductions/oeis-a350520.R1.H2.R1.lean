import OMAReductions.R_oeis_a350520_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree and derivative restrictions on binary compositional-square collisions

For n = 2^k and b = deg(f−g)>0, the term indexed by j in a composition
difference has degree n*j−(n−b)*2^v₂(j). Different positive indices have
different degrees. This forces a sparse support in both polynomials. When
2b ≤ n, the chain rule then forces both derivatives to be one.
-/

open Polynomial OMA.R_oeis_a350520_R1

namespace OMA.R_oeis_a350520_R1_H2_R1

private theorem vtwo_odd_mul (a oddPart : ℕ) (h : Odd oddPart) :
    ((2:ℕ)^a * oddPart).factorization 2 = a := by
  have hpos : oddPart ≠ 0 := by obtain ⟨z,hz⟩ := h; omega
  have hnd : ¬ 2 ∣ oddPart := by obtain ⟨z,hz⟩ := h; omega
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hpos, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

/-- The degrees attached to exponents 2^s (2u+1) are distinct for different exponents. -/
theorem degree_index_injective {k b s t u v : ℕ} (hb : 0 < b) (hbn : b < 2^k)
    (h : 2^s * (2^(k+1)*u + b) = 2^t * (2^(k+1)*v + b)) : s = t ∧ u = v := by
  obtain ⟨r,m,hm,hbr⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have hmpos : 1 ≤ m := by obtain ⟨z,hz⟩ := hm; omega
  have hsmall : 2^r ≤ b := by
    rw [hbr]
    simpa using Nat.mul_le_mul_left (2^r) hmpos
  have hr : r < k := by
    by_contra! hn
    exact (Nat.not_le_of_lt hbn) ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hsmall)
  have scale (x a : ℕ) :
      2^a * (2^(k+1)*x + b) = 2^(a+r) * (2^(k-r)*x*2+m) := by
    have hk : k+1 = r+(k-r)+1 := by omega
    rw [hbr, hk, pow_succ, pow_add, pow_add]
    ring
  have oddTerm (x : ℕ) : Odd (2^(k-r)*x*2 + m) := by
    obtain ⟨z,hz⟩ := hm
    exact ⟨2^(k-r)*x+z, by omega⟩
  have hj := congrArg (fun w : ℕ => w.factorization 2) h
  rw [scale u s, scale v t, vtwo_odd_mul _ _ (oddTerm u), vtwo_odd_mul _ _ (oddTerm v)] at hj
  have hst : s = t := by omega
  subst t
  have hsum := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := s)) h
  have huv : 2^(k+1)*u = 2^(k+1)*v := by omega
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := k+1)) huv⟩

theorem degree_at_index {k b j s u : ℕ} (hb : b ≤ 2^k)
    (hj : j = 2^s * (2*u+1)) :
    2^k*j - (2^k-b)*2^(j.factorization 2) = 2^s*(2^(k+1)*u+b) := by
  rw [hj, vtwo_odd_mul _ _ (show Odd (2*u+1) from ⟨u,rfl⟩)]
  have he : (2^k-b)*2^s + 2^s*(2^(k+1)*u+b) = 2^k*(2^s*(2*u+1)) := by
    calc
      _ = 2^s*(2^(k+1)*u + ((2^k-b)+b)) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hb, pow_succ]; ring
  omega

/-- No two positive exponents give the same degree in the difference of powers. -/
theorem collision_degrees_injective {k b i j : ℕ} (hb : 0 < b) (hbn : b < 2^k)
    (hi : 0 < i) (hj : 0 < j)
    (h : 2^k*i - (2^k-b)*2^(i.factorization 2) =
         2^k*j - (2^k-b)*2^(j.factorization 2)) : i = j := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  obtain ⟨t,_,⟨v,rfl⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  rw [degree_at_index hbn.le hs, degree_at_index hbn.le ht] at h
  obtain ⟨rfl,rfl⟩ := degree_index_injective hb hbn h
  exact hs.trans ht.symm

/-- A composition-degree bound restricts odd and non-additive exponents in the support. -/
theorem restrict_support_index {n b j : ℕ} (hb : 0 < b) (hn : b < n) (hj : 0 < j)
    (h : n*j-(n-b)*2^(j.factorization 2) ≤ n*b) :
    (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hv : j.factorization 2 = s := by
    rw [hs, vtwo_odd_mul _ _ (show Odd (2*u+1) from ⟨u,rfl⟩)]
  rw [hv] at h
  have hp : 0 < (2:ℕ)^s := Nat.pow_pos (by decide : 0 < 2)
  have hmul : (n-b)*2^s < n*2^s := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have hlt : n*j < n*(b+2^s) := by rw [Nat.mul_add]; omega
  have hjlt : j < b+2^s := by
    by_contra! hge
    exact (Nat.not_le_of_lt hlt) (Nat.mul_le_mul_left n hge)
  constructor
  · intro ho
    have hz : s = 0 := by
      have hf : j.factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        obtain ⟨w, hw⟩ := ho
        omega
      omega
    simpa [hz] using hjlt
  · intro hnp
    have hu : u ≠ 0 := by
      rintro rfl
      exact hnp s (by simpa using hs)
    have hsmall := Nat.mul_le_mul_left (2^s) (show 3 ≤ 2*u+1 by omega)
    omega

/-- The exact degree of a difference of equal powers over the binary field.
The odd part uses the geometric-sum estimate from the parent reduction.
The power of two acts by Frobenius. -/
theorem power_difference_degree {k b j : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = b) (hb : 0 < b) (hn : b < 2^k) (hj : 0 < j) :
    (f^j-g^j).natDegree = 2^k*j - (2^k-b)*2^(j.factorization 2) := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hne : f ≠ g := by
    rintro rfl
    simp at hd
    omega
  have hodd : Odd (2*u+1) := ⟨u,rfl⟩
  have hm : (f^(2*u+1)-g^(2*u+1)).natDegree = 2^k*((2*u+1)-1) + (f-g).natDegree :=
    le_antisymm (powerSubBound hf.natDegree_eq hg.natDegree_eq _) (powerSubOdd hf hg hodd hne)
  rw [degree_at_index hn.le hs]
  have hor : j = (2*u+1)*2^s := hs.trans (Nat.mul_comm ..)
  rw [hor, pow_mul, pow_mul, ← sub_pow_char_pow (f^(2*u+1)) (g^(2*u+1)) s,
    natDegree_pow, hm, hd]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem binary_comp_expansion (u v : (ZMod 2)[X]) :
    u.comp v = ∑ a ∈ u.support, v^a := by
  classical
  conv_lhs => lhs; rw [u.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(binary _).resolve_left (mem_support_iff.mp hi), C_1, one_mul]

/-- The top degree cannot cancel when the summands have pairwise distinct
degrees. Binary coefficients let us sum only the powers in the support. -/
theorem index_le_comp_difference {k b : ℕ} {f g : (ZMod 2)[X]}
    (hb : 0 < b) (hbn : b < 2^k)
    (hp : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2))
    (u : (ZMod 2)[X]) {j : ℕ} (hj : 0 < j) (hj' : j ∈ u.support) :
    2^k*j-(2^k-b)*2^(j.factorization 2) ≤ (u.comp f-u.comp g).natDegree := by
  classical
  rw [binary_comp_expansion u f, binary_comp_expansion u g, ← Finset.sum_sub_distrib, natDegree_sum_eq_of_disjoint]
  · rw [← hp j hj]
    exact Finset.le_sup (f := fun a : ℕ => (f^a-g^a).natDegree) hj'
  · intro a ha d hd had he
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun e => ha.2 (by simp [e]))
    have hd' : 0 < d := Nat.pos_of_ne_zero (fun e => hd.2 (by simp [e]))
    change (f^a-g^a).natDegree = (f^d-g^d).natDegree at he
    rw [hp a ha', hp d hd'] at he
    exact had (collision_degrees_injective hb hbn ha' hd' he)

/-- For either polynomial in a collision, odd support is at most b and all
nonlinear exponents are strictly smaller than 3b/2. -/
theorem collision_support {k b : ℕ} {f g : (ZMod 2)[X]}
    (hb : 0 < b) (hbn : b < 2^k) (hg : g.natDegree = 2^k)
    (hdeg : (f-g).natDegree = b) (he : f.comp f = g.comp g)
    (hp : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2))
    {j : ℕ} (hj : 0 < j) (hjs : j ∈ f.support) :
    (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
  apply restrict_support_index hb hbn hj
  have hh := index_le_comp_difference hb hbn hp f hj hjs
  rw [he, ← sub_comp, natDegree_comp, hg, ← natDegree_neg (g-f), neg_sub, hdeg, Nat.mul_comm b (2^k)] at hh
  exact hh

private lemma deriv_bounded {b : ℕ} (hb : 0 < b) (f : (ZMod 2)[X])
    (hs : ∀ j ∈ f.support, Odd j → j ≤ b) : f.derivative.natDegree < b := by
  suffices f.derivative.natDegree ≤ b-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_derivative]
  rcases Nat.even_or_odd (i+1) with ⟨t,ht⟩ | hodd
  · have hx : (i : ZMod 2)+1 = 0 := by
      rw [← Nat.cast_add_one, ht, Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [hx, mul_zero]
  · have hnot : i+1 ∉ f.support := by intro h; have := hs _ h hodd; omega
    rw [notMem_support_iff.mp hnot, zero_mul]

private lemma difference_upper {n b : ℕ} {f g : (ZMod 2)[X]}
    (hf : f.natDegree = n) (hg : g.natDegree = n) (hb : (f-g).natDegree = b)
    (p : (ZMod 2)[X]) :
    (p.comp f-p.comp g).natDegree ≤ n*(p.natDegree-1)+b := by
  classical
  rw [binary_comp_expansion p f, binary_comp_expansion p g, ← Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := powerSubBound hf hg i
  rw [hb] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n
    (Nat.sub_le_sub_right (le_natDegree_of_mem_supp _ hi) 1)) b)

/-- In the lower half of the difference-degree range, a separable collision
forces both formal derivatives to be one. -/
theorem small_derivative_one {k b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = b) (hb : 0 < b) (hhalf : 2*b ≤ 2^k)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
    f.derivative = 1 ∧ g.derivative = 1 := by
  have hbn : b < 2^k := by omega
  have hpf : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2) := fun j hj => power_difference_degree hf hg hd hb hbn hj
  have hlow := deriv_bounded hb f (fun j hj ho => (collision_support hb hbn hg.1 hd he hpf
    (j := j) (by obtain ⟨z,hz⟩ := ho; omega) hj).1 ho)
  let p := f.derivative
  let q := g.derivative
  have chain : p * p.comp f = q * q.comp g := by
    simpa only [derivative_comp] using congrArg derivative he
  have nz (r v : (ZMod 2)[X]) (hr : r ≠ 0) (hv : v.natDegree = 2^k) : r.comp v ≠ 0 := by
    intro hh
    rcases comp_eq_zero_iff.mp hh with h | h
    · exact hr h
    · have := congrArg natDegree h.2
      simp [hv] at this
  have p0 : p ≠ 0 := hdf
  have pf0 := nz p f p0 hf.1
  have nzprod : p * p.comp f ≠ 0 := mul_ne_zero p0 pf0
  have q0 : q ≠ 0 := by intro h; rw [chain,h,zero_mul] at nzprod; contradiction
  have qg0 := nz q g q0 hg.1
  have hdeq : p.natDegree = q.natDegree := by
    have h := congrArg natDegree chain
    simp only [natDegree_mul p0 pf0, natDegree_mul q0 qg0, natDegree_comp, hf.1,hg.1] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2^k))
    simpa only [Nat.mul_succ, Nat.add_comm] using h
  have heqp : p = q := by
    by_contra hpq
    have hne : p-q ≠ 0 := sub_ne_zero.mpr hpq
    have hpdeg : 0 < p.natDegree := by
      by_contra! hh
      have hpz : p.natDegree = 0 := by omega
      have hqz : q.natDegree = 0 := by omega
      exact hpq (((P_monic p p0).natDegree_eq_zero.mp hpz).trans
        ((P_monic q q0).natDegree_eq_zero.mp hqz).symm)
    have hdlt := (show IsMonicOfDegree p p.natDegree from ⟨rfl,P_monic p p0⟩).natDegree_sub_lt
      hpdeg.ne' (show IsMonicOfDegree q p.natDegree from ⟨hdeq.symm,P_monic q q0⟩)
    have heq : (p-q)*p.comp f = q*(q.comp g-p.comp f) := by
      rw [sub_mul,mul_sub,chain]
    have hrep : q.comp g-p.comp f = (q-p).comp g+(p.comp g-p.comp f) := by
      rw [sub_comp]; ring
    have hupper := natDegree_add_le ((q-p).comp g) (p.comp g-p.comp f)
    rw [← hrep,natDegree_comp,hg.1,← natDegree_neg (q-p),neg_sub] at hupper
    have hu := difference_upper hf.1 hg.1 hd p
    rw [← natDegree_neg (p.comp g-p.comp f),neg_sub] at hupper
    have hprod := natDegree_mul_le (p := q) (q := q.comp g-p.comp f)
    rw [← heq,natDegree_mul hne pf0,natDegree_comp,hf.1,← hdeq] at hprod
    have hm : p.natDegree < b := hlow
    have hn : 1 < 2^k := by omega
    rcases le_max_iff.mp hupper with hl | hl
    · have hh := Nat.mul_pos (show 0 < p.natDegree-(p-q).natDegree by omega)
          (show 0 < 2^k-1 by omega)
      have ha := Nat.sub_add_cancel hdlt.le
      have hn' := Nat.sub_add_cancel (show 1 ≤ 2^k by omega)
      nlinarith only [hh,hprod,hl,ha,hn',congrArg (fun a => a*(2^k-1)) ha,
        congrArg (fun a => p.natDegree*a) hn',congrArg (fun a => (p-q).natDegree*a) hn']
    · have ha := Nat.sub_add_cancel (show 1 ≤ p.natDegree by omega)
      nlinarith only [hu,hl,hprod,hm,hhalf,congrArg (fun a => 2^k*a) ha]
  have hcomp : p.comp f = p.comp g := by
    rw [← heqp] at chain
    exact mul_left_cancel₀ p0 chain
  have hpdeg : p.natDegree = 0 := by
    by_contra hp
    have hj := index_le_comp_difference hb hbn hpf p (Nat.pos_of_ne_zero hp)
      (natDegree_mem_support_of_nonzero p0)
    rw [hcomp,sub_self,natDegree_zero,← hpf _ (Nat.pos_of_ne_zero hp)] at hj
    have hge := power_difference_degree hf hg hd hb hbn (Nat.pos_of_ne_zero hp)
    obtain ⟨s,m,⟨u,rfl⟩,hx⟩ := Nat.exists_eq_two_pow_mul_odd hp
    rw [hge, degree_at_index hbn.le hx] at hj
    have : 0 < 2^s*(2^(k+1)*u+b) := Nat.mul_pos (by positivity) (by omega)
    omega
  exact ⟨(P_monic p p0).natDegree_eq_zero.mp hpdeg,
    heqp.symm.trans ((P_monic p p0).natDegree_eq_zero.mp hpdeg)⟩

/-- Exclude a collision of sparse polynomials of the form X plus a polynomial
in X². Their formal derivatives are both one. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2^k) → IsMonicOfDegree g (2^k) →
    ∀ b : ℕ, (f-g).natDegree = b → 0 < b → b < 2^k →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b)) → f.derivative = 1 → g.derivative = 1 →
    f.comp f ≠ g.comp g

/-- Exclude collisions with a nonconstant derivative. It suffices to consider
sparse pairs whose difference has degree strictly greater than half the degree. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2^k) → IsMonicOfDegree g (2^k) →
    ∀ b : ℕ, (f-g).natDegree = b → b < 2^k → 2^k < 2*b →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b)) → f.derivative ≠ 0 →
    ¬(f.derivative = 1 ∧ g.derivative = 1) → f.comp f ≠ g.comp g

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H2 := by
  intro hone hlarge k hk f g hfm hfn hgm hgn hdn he
  by_contra hb'
  let b := (f-g).natDegree
  have hb : 0 < b := Nat.pos_of_ne_zero hb'
  have hf : IsMonicOfDegree f (2^k) := ⟨hfn,hfm⟩
  have hg : IsMonicOfDegree g (2^k) := ⟨hgn,hgm⟩
  have hbn : b < 2^k := hf.natDegree_sub_lt (by positivity) hg
  have hgb : (g-f).natDegree = b := by
    rw [← natDegree_neg (g-f),neg_sub]
  have sparse {u v : (ZMod 2)[X]} (hu : IsMonicOfDegree u (2^k))
      (hv : IsMonicOfDegree v (2^k)) (hd : (u-v).natDegree = b)
      (he' : u.comp u = v.comp v) : ∀ j ∈ u.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) :=
    fun _ hj hp => collision_support hb hbn hv.1 hd he'
      (fun _ hi => power_difference_degree hu hv hd hb hbn hi) hp hj
  have sf := sparse hf hg rfl he
  have sg := sparse hg hf hgb he.symm
  have both (p : (ZMod 2)[X]) (h : p = f ∨ p = g) : ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
    rcases h with rfl | rfl
    · exact sf
    · exact sg
  by_cases hu : f.derivative = 1 ∧ g.derivative = 1
  · exact hone k hk f g hf hg b rfl hb hbn both hu.1 hu.2 he
  · have hgt : 2^k < 2*b := Nat.lt_of_not_ge (fun hhalf =>
      hu (small_derivative_one hf hg rfl hb hhalf hdn he))
    exact hlarge k hk f g hf hg b rfl hbn hgt both hdn hu he

end OMA.R_oeis_a350520_R1_H2_R1
