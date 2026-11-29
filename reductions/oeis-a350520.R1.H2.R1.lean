import OMAReductions.R_oeis_a350520_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.IntervalCases

/-!
# Degree and derivative restrictions on binary compositional-square collisions

For n = 2^k and b = deg(f−g)>0, the term indexed by j in a composition
difference has degree n*j−(n−b)*2^v₂(j). Different positive indices have
different degrees. This forces a sparse support in both polynomials. When
2b ≤ n, the chain rule then forces both derivatives to be one. The peak
indices in degree 32 leave two nonlinear cases, which are distinguished by
coefficients 64 and 144, or by coefficient 684. Frobenius transfers this
calculation to smaller degrees, and descent handles inseparable polynomials.
Hugo Pfoertner stated the comparison conjecture in OEIS A350520. The odd-part
degree estimate and the Frobenius descent come from @darylmartis's merged
parent reduction. The published numerical verification stopped at degree 16.
https://github.com/lefttosolve2/open-math-agents/pull/87482#issuecomment-7255836462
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

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
/-- Classify all inputs, including inseparable ones, in degrees 4, 8, 16 and 32. -/
theorem through_degree32 :
    ∀ n ∈ [4,8,16,32], ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n →
      IsMonicOfDegree g n → f.comp f = g.comp g → (f-g).natDegree = 0 := by
  let D (k w j : ℕ) : ℕ := 2^k*j-(2^k-w)*2^(j.factorization 2)

  have frob_comp (p : (ZMod 2)[X]) (k : ℕ) : p.comp (X^(2^k) : (ZMod 2)[X]) = p^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : (X^(2^(k+1)) : (ZMod 2)[X]) = (X^2).comp (X^(2^k)) := by
        rw [pow_comp,X_comp, ← pow_mul, pow_succ]
      rw [hx,← comp_assoc, show p.comp (X^2) = p^2 from expand_as_square p, pow_comp,ih,
        ← pow_mul,pow_succ]

  /- Removing the leading Frobenius turns an equality of iterates into an equality
  of two composition differences with different inner difference degrees. -/
  have collision_peak_identity {k : ℕ} {f g u : (ZMod 2)[X]}
      (hf : f = X^(2^k)+u) (he : f.comp f = g.comp g) :
      u.comp f-u.comp g = (f-g).comp g-(f-g).comp (X^(2^k)) := by
    have hff : f.comp f = f^(2^k)+u.comp f := by
      conv_lhs => lhs; rw [hf]
      simp [add_comp,pow_comp]
    have hfg : f.comp g = g^(2^k)+u.comp g := by
      conv_lhs => lhs; rw [hf]
      simp [add_comp,pow_comp]
    have hgf : (f-g)^(2^k) = f^(2^k)-g^(2^k) := sub_pow_char_pow _ _ _
    rw [frob_comp, hgf, sub_comp, ← he, hff,hfg]
    simp only [CharTwo.sub_eq_add]
    simp [add_assoc,add_left_comm,add_comm]
    rw [← add_assoc (g^(2^k)) (g^(2^k)), CharTwo.add_self_eq_zero, zero_add,
      ← add_assoc (f^(2^k)) (f^(2^k)), CharTwo.add_self_eq_zero, zero_add]

  have positive_term {k w j : ℕ} (hw : 0 < w) (hwn : w < 2^k) (hj : 0 < j) :
      0 < D k w j := by
    obtain ⟨s,m,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    dsimp only [D]; rw [degree_at_index hwn.le hs]
    exact Nat.mul_pos (by positivity) (by omega)

  /- A positive composition difference attains its highest degree at a supported
  positive exponent of the outer polynomial. -/
  have peak_index {k w : ℕ} {f g p : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hd : (f-g).natDegree = w) (hw : 0 < w) (hwn : w < 2^k)
      (hp : 0 < p.natDegree) :
      ∃ j ∈ p.support, 0 < j ∧
        (p.comp f-p.comp g).natDegree = D k w j ∧
        ∀ i ∈ p.support, 0 < i → D k w i ≤ D k w j := by
    classical
    have hpower (j : ℕ) (hj : 0 < j) :
        (f^j-g^j).natDegree = D k w j := power_difference_degree hf hg hd hw hwn hj
    have hlower (i : ℕ) (hi : i ∈ p.support) (hp' : 0 < i) :
        D k w i ≤ (p.comp f-p.comp g).natDegree :=
      index_le_comp_difference hw hwn hpower p hp' hi
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hlead := natDegree_mem_support_of_nonzero hp0
    have pos := (positive_term hw hwn hp).trans_le (hlower _ hlead hp)
    let T (j : ℕ) := (f^j-g^j).natDegree
    obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup p.support ⟨p.natDegree, hlead⟩ T
    have hupper : (p.comp f-p.comp g).natDegree ≤ T j := by
      rw [binary_comp_expansion p f,binary_comp_expansion p g,← Finset.sum_sub_distrib]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact hmax ▸ Finset.le_sup (f := T) hi
    have hjpos : 0 < j := by
      by_contra! h
      have h0 : j = 0 := by omega
      simp [T,h0] at hupper
      omega
    have hmax' : (p.comp f-p.comp g).natDegree = D k w j :=
      (hupper.trans_eq (hpower j hjpos)).antisymm (hlower j hj hjpos)
    exact ⟨j,hj,hjpos,hmax',fun i hi hpos => hmax' ▸ hlower i hi hpos⟩

  have D_strict {k b s j : ℕ} (h : s < b) (hb : b < 2^k) (hj : 0 < j) :
      D k s j < D k b j := by
    obtain ⟨e,_,⟨u,rfl⟩,hu⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    dsimp only [D]; rw [degree_at_index (h.trans hb).le hu,degree_at_index hb.le hu]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

  /- Numeric peaks when the larger tail has the same degree as the difference.
  The peak index on the smaller-weight side cannot exceed the smaller tail. -/
  let LowerPeak (k b s : ℕ) : Prop :=
    ∃ i j, 0 < i ∧ i ≤ b ∧ 0 < j ∧ j ≤ s ∧ D k b i = D k s j ∧
      D k b b ≤ D k b i ∧ D k s b ≤ D k b i

  /- Numeric peaks when the two tails have the same degree. -/
  let HigherPeak (k b l : ℕ) : Prop :=
    ∃ i j, 0 < i ∧ i ≤ l ∧ 0 < j ∧ j ≤ b ∧ D k b i = D k l j ∧
      D k b l ≤ D k b i ∧ D k l b ≤ D k b i

  have tail_patterns {k b : ℕ} {f g u v : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hfu : f = X^(2^k)+u) (hgv : g = X^(2^k)+v)
      (hcol : f.comp f = g.comp g) (hb : 0 < b) (hdeg : (f-g).natDegree = b)
      (hlo : 0 < v.natDegree) (hord : v.natDegree ≤ u.natDegree)
      (hu : u.natDegree < 2^k) :
      (v.natDegree < b ∧ u.natDegree = b ∧ LowerPeak k b v.natDegree) ∨
      (b < v.natDegree ∧ u.natDegree = v.natDegree ∧ HigherPeak k b v.natDegree) := by
    have he := collision_peak_identity hfu hcol
    have hz : f-g = u-v := by rw [hfu,hgv]; ring
    have hvw : (g-X^(2^k)).natDegree = v.natDegree := by rw [hgv,add_sub_cancel_left]
    have hun : u ≠ 0 := by rintro rfl; simp at hord; omega
    have hvn : v ≠ 0 := by rintro rfl; simp at hlo
    have hhn : f-g ≠ 0 := by intro e; rw [e,natDegree_zero] at hdeg; omega
    have hbn : b<2^k := by rw [←hdeg]; exact hf.natDegree_sub_lt (by positivity) hg
    obtain ⟨i,hi,hip,hw,hmax⟩ := peak_index hf hg hdeg hb hbn (hlo.trans_le hord)
    obtain ⟨j,hj,hjp,hr,hmax'⟩ := peak_index hg (isMonicOfDegree_X_pow (ZMod 2) (2^k)) hvw hlo
      (hord.trans_lt hu) (show 0 < (f-g).natDegree by omega)
    have hpeak : D k b i = D k v.natDegree j := by rw [←hw,←hr,he]
    have hi' := le_natDegree_of_mem_supp _ hi
    have hj' := le_natDegree_of_mem_supp _ hj
    have topu := hmax _ (natDegree_mem_support_of_nonzero hun) (hlo.trans_le hord)
    have toph := hmax' _ (natDegree_mem_support_of_nonzero hhn) (show 0 < (f-g).natDegree by omega)
    rw [hdeg,← hpeak] at toph
    by_cases hl : v.natDegree < u.natDegree
    · have hub : u.natDegree = b := by
        rw [hz,natDegree_sub_eq_left_of_natDegree_lt hl] at hdeg
        exact hdeg
      have hjs : j ≤ v.natDegree := by
        by_contra! hx
        have hjnz := mem_support_iff.mp hj
        rw [hz, coeff_sub,coeff_eq_zero_of_natDegree_lt hx,sub_zero] at hjnz
        have hh := hmax j (mem_support_iff.mpr hjnz) hjp
        rw [hpeak] at hh
        have hsmall : v.natDegree < b := hl.trans_eq hub
        exact (Nat.not_le_of_lt (D_strict hsmall hbn hjp)) hh
      refine Or.inl ⟨hl.trans_eq hub,hub,i,j,hip,hi'.trans_eq hub,hjp,hjs,hpeak,?_,toph⟩
      simpa [hub] using topu
    · have huv : u.natDegree = v.natDegree := by omega
      have hmono (p : (ZMod 2)[X]) (hnp : p ≠ 0) : p.Monic := P_monic p hnp
      have hlt := (show IsMonicOfDegree u v.natDegree from ⟨huv,hmono u hun⟩).natDegree_sub_lt
        hlo.ne' (show IsMonicOfDegree v v.natDegree from ⟨rfl,hmono v hvn⟩)
      rw [← hz,hdeg] at hlt
      exact Or.inr ⟨hlt,huv,i,j,hip,hi'.trans_eq huv,hjp,hj'.trans_eq hdeg,hpeak,huv ▸ topu,toph⟩

  /- Only the five possible powers of two dividing a positive exponent below
  32 occur in the finite degree check. -/
  let weight (i : ℕ) : ℕ :=
    if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else 16

  have weight_ok (i : Fin 32) (hi : 0 < i.val) :
      2^(i.val.factorization 2) = weight i.val := by
    obtain ⟨t,m,⟨u,hm⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
    have hodd : ¬ 2 ∣ m := by omega
    have hm0 : 0 < m := by omega
    have hval : i.val.factorization 2 = t := by
      rw [ht,Nat.factorization_mul (by positivity) hm0.ne',Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hodd,add_zero]
    have hsmall : t ≤ 4 := by
      by_contra! h
      have h5 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ t by omega)
      have hh := Nat.mul_le_mul_left (2^t) hm0
      have hi32 := i.isLt
      omega
    rw [hval]
    have he := i.isLt
    interval_cases t <;> norm_num [weight] at * <;> split_ifs <;> omega

  let degree (b j : ℕ) := 32*j-(32-b)*weight j
  have degree_ok (b i : Fin 32) (hi : 0 < i.val) :
      D 5 b i = degree b i := by
    simp only [D,degree,weight_ok i hi]
    rfl

  let GoodPair (b l : ℕ) : Prop :=
    b = 1 ∨ b = 2 ∨ b = 4 ∨ (b = 8 ∧ l = 16) ∨ (b = 22 ∧ l = 24)

  let instGood (b l : ℕ) : Decidable (GoodPair b l) := by unfold GoodPair; infer_instance

  /- Check only the indices whose degree can reach the two leading terms.
  The preliminary upper bound uses D(w,j) ≤ 32(j−1)+w. -/
  let checkPair (b l : Fin 32) : Bool :=
    let w := b.val
    let s := l.val
    let same := w < s
    let a := if same then s else w
    let z := if same then w else s
    let top := max (degree w a) (degree s w)
    if w = 0 ∨ s = 0 ∨ w = s ∨ (same ∧ GoodPair w s) ∨ 32*(z-1)+s < top then true else
      (List.range (a+1)).all fun i =>
        if i = 0 ∨ degree w i < top then true else
          (List.range (z+1)).all fun j => decide (j = 0 ∨ degree w i ≠ degree s j)

  have allPairs : ∀ b l : Fin 32, checkPair b l = true := by
    dsimp only [checkPair,GoodPair,degree,weight,instGood]
    decide


  have degree_upper {l j : ℕ} (hl : l < 32) (hj : 0 < j) :
      degree l j ≤ 32*(j-1)+l := by
    have hw : 1 ≤ weight j := by unfold weight; split_ifs <;> decide
    have h := Nat.mul_le_mul_left (32-l) hw
    unfold degree
    omega

  have checked {b l i j : Fin 32} (hb : 0 < b.val) (hl : 0 < l.val)
      (hd : b.val ≠ l.val) (hng : ¬(b.val < l.val ∧ GoodPair b l))
      (hi : 0 < i.val) (hj : 0 < j.val)
      (him : i.val ≤ if b.val < l.val then l.val else b.val)
      (hjm : j.val ≤ if b.val < l.val then b.val else l.val)
      (eq : D 5 b i = D 5 l j)
      (ht1 : D 5 b (if b.val < l.val then l.val else b.val) ≤ D 5 b i)
      (ht2 : D 5 l b ≤ D 5 b i) : False := by
    let a := if b.val < l.val then l.val else b.val
    let z := if b.val < l.val then b.val else l.val
    let top := max (degree b a) (degree l b)
    have ha : D 5 b a = degree b a := by
      dsimp [a]; split
      · exact degree_ok b l hl
      · exact degree_ok b b hb
    have htop : top ≤ degree b i := by
      apply max_le
      · rw [← ha,← degree_ok b i hi]
        exact ht1
      · rw [← degree_ok l b hb,← degree_ok b i hi]
        exact ht2
    rw [degree_ok b i hi,degree_ok l j hj] at eq
    have hu := degree_upper l.isLt hj
    have hz : j.val ≤ z := hjm
    have stop : ¬ (b.val = 0 ∨ l.val = 0 ∨ b.val = l.val ∨
        (b.val < l.val ∧ GoodPair b l) ∨ 32*(z-1)+l.val < top) := by
      intro h
      rcases h with h | h | h | h | h
      · exact hb.ne' h
      · exact hl.ne' h
      · exact hd h
      · exact hng h
      · have hbound : top ≤ 32*(z-1)+l.val := calc
          top ≤ degree b i := htop
          _ = degree l j := eq
          _ ≤ 32*(j.val-1)+l.val := hu
          _ ≤ 32*(z-1)+l.val := Nat.add_le_add_right
            (Nat.mul_le_mul_left 32 (Nat.sub_le_sub_right hz 1)) _
        exact (not_lt_of_ge hbound) h
    have h := allPairs b l
    change (if b.val = 0 ∨ l.val = 0 ∨ b.val = l.val ∨
        (b.val < l.val ∧ GoodPair b l) ∨ 32*(z-1)+l.val < top then true else
        (List.range (a+1)).all fun x => if x = 0 ∨ degree b x < top then true else
          (List.range (z+1)).all fun y => decide (y = 0 ∨ degree b x ≠ degree l y)) = true at h
    rw [if_neg stop,List.all_eq_true] at h
    have hix : i.val ≤ a := him
    have h' := h i.val (List.mem_range.mpr (by omega))
    rw [if_neg (by omega),List.all_eq_true] at h'
    have h'' := h' j.val (List.mem_range.mpr (by omega))
    simp [Nat.ne_of_gt hj,eq] at h''

  have lower_empty {b s : ℕ} (hs : 0 < s) (hb : s < b) (hn : b < 32) :
      ¬ LowerPeak 5 b s := by
    rintro ⟨i,j,hi,him,hj,hjm,he,ht1,ht2⟩
    let B : Fin 32 := ⟨b,hn⟩
    let S : Fin 32 := ⟨s,by omega⟩
    let I : Fin 32 := ⟨i,by omega⟩
    let J : Fin 32 := ⟨j,by omega⟩
    have hfalse : ¬ B.val < S.val := by dsimp [B,S]; omega
    exact checked (b:=B) (l:=S) (i:=I) (j:=J) (by dsimp [B]; omega) hs
      (by dsimp [B,S]; omega) (fun h => hfalse h.1) hi hj
      (by simp only [if_neg hfalse]; exact him) (by simp only [if_neg hfalse]; exact hjm) he
      (by simp only [if_neg hfalse]; exact ht1) ht2

  have higher_good {b l : ℕ} (hb : 0 < b) (hl : b < l) (hn : l < 32) :
      HigherPeak 5 b l → GoodPair b l := by
    rintro ⟨i,j,hi,him,hj,hjm,he,ht1,ht2⟩
    by_contra hbad
    let B : Fin 32 := ⟨b,by omega⟩
    let L : Fin 32 := ⟨l,hn⟩
    let I : Fin 32 := ⟨i,by omega⟩
    let J : Fin 32 := ⟨j,by omega⟩
    have htrue : B.val < L.val := hl
    exact checked (b:=B) (l:=L) (i:=I) (j:=J) hb (by dsimp [L]; omega)
      htrue.ne (fun h => hbad h.2) hi hj (by simp only [if_pos htrue]; exact him)
      (by simp only [if_pos htrue]; exact hjm) he (by simp only [if_pos htrue]; exact ht1) ht2

  let frobSupport (f : (ZMod 2)[X]) : Prop :=
    ∀ j ∈ f.support, ∃ r : ℕ, j = 2^r

  have frobSub (f : (ZMod 2)[X]) (hf : frobSupport f) (u v : (ZMod 2)[X]) :
      f.comp (u-v) = f.comp u - f.comp v := by
    rw [binary_comp_expansion, binary_comp_expansion f u, binary_comp_expansion f v,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨r,rfl⟩ := hf i hi
    exact sub_pow_char_pow u v r

  have frobAdd (f : (ZMod 2)[X]) (hf : frobSupport f) (u v : (ZMod 2)[X]) :
      f.comp (u+v) = f.comp u + f.comp v := by
    simpa only [CharTwo.sub_eq_add] using frobSub f hf u v

  have frobX (p : (ZMod 2)[X]) (r : ℕ) : p.comp (X^(2^r) : (ZMod 2)[X]) = p^(2^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hx : (X^(2^(r+1)) : (ZMod 2)[X]) = (X^2).comp (X^(2^r)) := by
        rw [pow_comp,X_comp, ← pow_mul, pow_succ]
      rw [hx,← comp_assoc, show p.comp (X^2) = p^2 from expand_as_square p, pow_comp,ih,
        ← pow_mul,pow_succ]

  have frobDoubleSum (f g : (ZMod 2)[X]) (hf : frobSupport f) :
      f.comp g = ∑ i ∈ f.support, ∑ j ∈ g.support, (X^(i*j) : (ZMod 2)[X]) := by
    rw [binary_comp_expansion]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨r,rfl⟩ := hf i hi
    rw [← frobX, binary_comp_expansion]
    simp only [pow_mul]

  have frobComm (f g : (ZMod 2)[X]) (hf : frobSupport f) (hg : frobSupport g) :
      f.comp g = g.comp f := by
    rw [frobDoubleSum f g hf, frobDoubleSum g f hg, Finset.sum_comm]
    simp only [Nat.mul_comm]

  have clearConst (f : (ZMod 2)[X]) (hf : ∀ j ∈ f.support, 0 < j → ∃ r : ℕ, j = 2^r) :
      frobSupport (f.erase 0) := by
    intro j hj
    rw [support_erase] at hj
    exact hf j (Finset.mem_erase.mp hj).2 (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)

  have affine_repr (f : (ZMod 2)[X]) : f = C (f.coeff 0) + f.erase 0 :=
    (f.monomial_add_erase 0).symm

  have affine_iterate (f : (ZMod 2)[X]) (hf : frobSupport (f.erase 0)) :
      ∃ c : ZMod 2, f.comp f = (f.erase 0).comp (f.erase 0) + C c := by
    use f.coeff 0 + (f.erase 0).eval (f.coeff 0)
    calc
      f.comp f = (C (f.coeff 0) + f.erase 0).comp f := congrArg (fun p : (ZMod 2)[X] => p.comp f) (affine_repr f)
      _ = C (f.coeff 0) + (f.erase 0).comp f := by rw [add_comp, C_comp]
      _ = C (f.coeff 0) + (f.erase 0).comp (C (f.coeff 0) + f.erase 0) :=
        congrArg (fun p : (ZMod 2)[X] => C (f.coeff 0) + (f.erase 0).comp p) (affine_repr f)
      _ = _ := by rw [frobAdd _ hf, comp_C, map_add]; abel

  /- With only a constant and Frobenius monomials in each polynomial, equality of
  the second iterates forces their nonconstant terms to agree. -/
  have affine_additive_rigidity {f g : (ZMod 2)[X]}
      (hf : ∀ j ∈ f.support, 0 < j → ∃ r : ℕ, j = 2^r)
      (hg : ∀ j ∈ g.support, 0 < j → ∃ r : ℕ, j = 2^r)
      (he : f.comp f = g.comp g) : (f-g).natDegree = 0 := by
    let F := f.erase 0
    let G := g.erase 0
    have hF : frobSupport F := clearConst f hf
    have hG : frobSupport G := clearConst g hg
    obtain ⟨a,ha⟩ := affine_iterate f hF
    obtain ⟨b,hb⟩ := affine_iterate g hG
    have hes : F.comp F + C a = G.comp G + C b := ha.symm.trans (he.trans hb)
    have hq : (F-G).comp (F-G) = C (b-a) := by
      rw [sub_comp, frobSub F hF, frobSub G hG, frobComm F G hF hG, map_sub]
      have cancel (u v w : (ZMod 2)[X]) : u-v-(v-w) = u-w := by
        simp only [CharTwo.sub_eq_add]
        calc u+v+(v+w) = u+(v+v)+w := by ac_rfl
             _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [cancel, sub_eq_sub_iff_add_eq_add, add_comm (C b)]
      exact hes
    have deg : (F-G).natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hq
      rw [natDegree_comp, natDegree_C] at h
      exact (Nat.mul_eq_zero.mp h).elim id id
    have hd : f-g = (F-G) + C (f.coeff 0 - g.coeff 0) := by
      conv_lhs => rw [affine_repr f, affine_repr g]
      rw [map_sub]; dsimp [F,G]; abel
    rw [hd]
    exact Nat.eq_zero_of_le_zero ((natDegree_add_le ..).trans (by simp [deg]))

  have mul_degree_lt {p q : (ZMod 2)[X]} {a b d : ℕ}
      (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) (hd : a+b<d) :
      (p*q).coeff d = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add hp hq)).trans_lt hd)

  have power_eight_684 (p : (ZMod 2)[X]) : (p^8).coeff 684 = 0 := by
    change (p^(2^3)).coeff 684 = 0
    rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (by decide : 0 < 2^3)]
    simp

  have power_twenty_two {f q : (ZMod 2)[X]} (hf : f = X^32+q)
      (hq : q.natDegree ≤ 24) : (f^22).coeff 684 = f.coeff 22 := by
    have hfd : f.natDegree ≤ 32 := by
      rw [hf]
      apply (natDegree_add_le ..).trans
      simp [hq.trans (by decide : 24 ≤ 32)]
    have h4 : f^4 = X^128+q^4 := by
      rw [hf]
      calc
        _ = (X^32)^4+q^4 := add_pow_char_pow (X^32 : (ZMod 2)[X]) q 2 2
        _ = _ := congrArg (fun y : (ZMod 2)[X] => y+q^4) ((pow_mul X 32 4).symm)
    have h16 : f^16 = X^512+q^16 := by
      rw [hf]
      calc
        _ = (X^32)^16+q^16 := add_pow_char_pow (X^32 : (ZMod 2)[X]) q 2 4
        _ = _ := congrArg (fun y : (ZMod 2)[X] => y+q^16) ((pow_mul X 32 16).symm)
    have hsup {u : (ZMod 2)[X]} {a : ℕ} (hu : u.natDegree ≤ a) (k : ℕ) :
        (u^k).natDegree ≤ k*a := by
      rw [natDegree_pow]; exact Nat.mul_le_mul_left k hu
    have htail : (q^16*f^6).coeff 684=0 :=
      mul_degree_lt (hsup hq 16) (hsup hfd 6) (by decide)
    have htail' : (q^4*f^2).coeff 172=0 :=
      mul_degree_lt (hsup hq 4) (hsup hfd 2) (by decide)
    rw [show f^22 = f^16*f^6 from (pow_add f 16 6), h16, add_mul, coeff_add, htail,
      add_zero, coeff_X_pow_mul', if_pos (by decide : 512 ≤ 684)]
    change (f^6).coeff 172 = _
    rw [show f^6 = f^4*f^2 from (pow_add f 4 2), h4, add_mul, coeff_add, htail',
      add_zero, coeff_X_pow_mul', if_pos (by decide : 128 ≤ 172)]
    change (f^2).coeff 44 = f.coeff 22
    rw [← map_frobenius_expand, coeff_map, coeff_expand (by decide : 0 < 2)]
    have h : ∀ x : ZMod 2, frobenius (ZMod 2) 2 x=x := by decide
    simpa using h (f.coeff 22)

  /- The 684th coefficient of the second iterate recovers the 22nd input
  coefficient. It works for arbitrary tails of degree at most 22. -/
  have coeff_684 {f r : (ZMod 2)[X]} (hf : f = X^32+X^24+r)
      (hr : r.natDegree ≤ 22) : (f.comp f).coeff 684 = f.coeff 22 := by
    have hr24 : (X^24+r).natDegree ≤ 24 := (natDegree_add_le ..).trans (by
      simp [hr.trans (by decide : 22 ≤ 24)])
    have hf' : f=X^32+(X^24+r) := by rw [hf,add_assoc]
    have hf32 : f.natDegree ≤ 32 := by
      rw [hf']; apply (natDegree_add_le ..).trans
      simp [hr24.trans (by decide : 24 ≤ 32)]
    have h22 := power_twenty_two hf' hr24
    have hfc : f.coeff 22 = r.coeff 22 := by rw [hf]; simp [coeff_X_pow]
    have hrcomp : (r.comp f).coeff 684 = f.coeff 22 := by
      rw [binary_comp_expansion, finsetSum_coeff, Finset.sum_eq_single 22, h22]
      · intro i hi hne
        have hid := le_natDegree_of_mem_supp _ hi
        have hsmall : i ≤ 21 := by omega
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_pow]
        exact (Nat.mul_le_mul hsmall hf32).trans_lt (by decide)
      · intro hn
        rw [h22, hfc]
        exact notMem_support_iff.mp hn
    have h32 : (f^32).coeff 684=0 := by
      convert power_eight_684 (f^4) using 1; rw [← pow_mul]
    have h24 : (f^24).coeff 684=0 := by
      convert power_eight_684 (f^3) using 1; rw [← pow_mul]
    calc
      (f.comp f).coeff 684 = ((X^32+X^24+r).comp f).coeff 684 :=
        congrArg (fun t : (ZMod 2)[X] => (t.comp f).coeff 684) hf
      _ = _ := by simp only [add_comp, pow_comp, X_comp, coeff_add, h32, h24, zero_add, hrcomp]

  have coeff_binary_frob (f : (ZMod 2)[X]) (s d : ℕ) :
      (f^(2^s)).coeff d = if 2^s ∣ d then f.coeff (d / (2^s)) else 0 := by
    rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (by positivity), iterateFrobenius_def]
    let a : ZMod 2 := if 2^s ∣ d then f.coeff (d / (2^s)) else 0
    change a^(2^s)=a
    have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
    rcases h a with he | he <;> rw [he] <;> simp

  let shortTail (a b c d e : ZMod 2) (z : (ZMod 2)[X]) : (ZMod 2)[X] :=
    z^32+z^16+C e*z^8+C d*z^6+C c*z^4+C b*z^2+z+C a

  have eval_shortTail (a b c d e : ZMod 2) (z : (ZMod 2)[X]) :
      (shortTail a b c d e X).comp z = shortTail a b c d e z := by
    simp [shortTail]

  /- In the sparse family with degrees 32 and 16, the sum of two output
  coefficients recovers the eighth input coefficient. -/
  have coeff_eight_shortTail (a b c d e : ZMod 2) :
      let f := shortTail a b c d e X
      (f.comp f).coeff 64 + (f.comp f).coeff 144 = e := by
    let f := shortTail a b c d e X
    change (f.comp f).coeff 64 + (f.comp f).coeff 144 = e
    have h2 (j : ℕ) := coeff_binary_frob f 1 j
    have h4 (j : ℕ) := coeff_binary_frob f 2 j
    have h8 (j : ℕ) := coeff_binary_frob f 3 j
    have h16 (j : ℕ) := coeff_binary_frob f 4 j
    have h32 (j : ℕ) := coeff_binary_frob f 5 j
    simp only [Nat.reducePow] at h2 h4 h8 h16 h32
    have h3 : f^3 = shortTail a b c d e X * f^2 := by rw [show 3 = 1+2 by decide, pow_add,pow_one]
    have h3c (n : ℕ) : (f^3).coeff n =
        (if 32≤n then (f^2).coeff (n-32) else 0) +
        (if 16≤n then (f^2).coeff (n-16) else 0) +
        e*(if 8≤n then (f^2).coeff (n-8) else 0) +
        d*(if 6≤n then (f^2).coeff (n-6) else 0) +
        c*(if 4≤n then (f^2).coeff (n-4) else 0) +
        b*(if 2≤n then (f^2).coeff (n-2) else 0) +
        (if 1≤n then (f^2).coeff (n-1) else 0) + a*(f^2).coeff n := by
      rw [h3]
      conv_lhs => dsimp only [shortTail]; rw [← pow_one (X : (ZMod 2)[X])]
      simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul', ← pow_mul,
        one_mul]
    have h6 (j : ℕ) : (f^6).coeff j =
        if 2 ∣ j then (f^3).coeff (j/2) else 0 := by
      rw [show 6=3*2 by decide,pow_mul]
      exact coeff_binary_frob (f^3) 1 j
    have hsmall (n : ℕ) : f.coeff n =
        (if n=32 then 1 else 0)+(if n=16 then 1 else 0)+
        (if n=8 then e else 0)+(if n=6 then d else 0)+
        (if n=4 then c else 0)+(if n=2 then b else 0)+
        (if n=1 then 1 else 0)+(if n=0 then a else 0) := by
      simp only [f, shortTail, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_X, coeff_C, show (1=n) ↔ (n=1) from eq_comm]
    have hfcomp : f.comp f = shortTail a b c d e f := eval_shortTail a b c d e f
    rw [hfcomp]
    simp only [shortTail, coeff_add, coeff_C_mul, coeff_C, h32, h16, h8, h6, h4, h2, h3c, hsmall]
    norm_num
    exact (show ∀ a b c d e : ZMod 2,
        b + c + e*e + d*(a+e+a) + c + b + d*e = e by decide) a b c d e

  have binary_head {p : (ZMod 2)[X]} {n : ℕ} (hn : n ≠ 0) (hp : p.natDegree=n) :
      p.coeff n = 1 := by
    have pp : p ≠ 0 := by rintro rfl; simp at hp; omega
    have h : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr pp
    exact (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) _ |>.resolve_left (hp ▸ h)

  have degree_excluded_of_equal_coeff {f g : (ZMod 2)[X]} {n : ℕ} (hn : n ≠ 0)
      (hh : f.coeff n = g.coeff n) : (f-g).natDegree ≠ n := by
    intro he
    have hl := binary_head hn he
    rw [coeff_sub, hh, sub_self] at hl
    exact zero_ne_one hl

  have short_of_conditions {f : (ZMod 2)[X]} (hf : (f-X^32).natDegree = 16)
      (hd : f.derivative=1) (hs : ∀ j∈f.support, 0<j → D 5 8 j ≤ 32*8) :
      f = shortTail (f.coeff 0) (f.coeff 2) (f.coeff 4) (f.coeff 6) (f.coeff 8) X := by
    have h16 := binary_head (by decide : 16≠0) hf
    simp [coeff_sub,coeff_X_pow] at h16
    have h1 := congrArg (fun q : (ZMod 2)[X] => q.coeff 0) hd
    simp [coeff_derivative] at h1
    have ho (t : ℕ) (ht : 0<t) : f.coeff (2*t+1) = 0 := by
      have hh := congrArg (fun q : (ZMod 2)[X] => q.coeff (2*t)) hd
      have hh0 : 2*t≠0 := by omega
      simpa [coeff_derivative, coeff_one, hh0, Nat.cast_mul,
        show (2:ZMod 2)=0 by decide] using hh
    have even_hole (n : ℕ) (hn : 0<n) (hn' : 32*8 < D 5 8 n) : f.coeff n=0 := by
      by_contra! hz
      exact (Nat.not_lt_of_ge (hs n (mem_support_iff.mpr hz) hn)) hn'
    have h10 := even_hole 10 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=2) (by decide) (by decide)]
      decide)
    have h12 := even_hole 12 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=2) (u:=1) (by decide) (by decide)]
      decide)
    have h14 := even_hole 14 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=3) (by decide) (by decide)]
      decide)
    have h3 := ho 1 (by decide)
    have h5 := ho 2 (by decide)
    have h7 := ho 3 (by decide)
    have h9 := ho 4 (by decide)
    have h11 := ho 5 (by decide)
    have h13 := ho 6 (by decide)
    have h15 := ho 7 (by decide)
    norm_num at h3 h5 h7 h9 h11 h13 h15
    ext j
    by_cases hj : 16<j
    · have ha : (f-X^32).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have ha' := sub_eq_zero.mp (show f.coeff j - (X^32 : (ZMod 2)[X]).coeff j = 0 by
        simpa only [coeff_sub] using ha)
      have hz0 : j≠0 := by omega
      have hz1 : 1≠j := by omega
      have hz2 : j≠2 := by omega
      have hz4 : j≠4 := by omega
      have hz6 : j≠6 := by omega
      have hz8 : j≠8 := by omega
      have hz16 : j≠16 := by omega
      simpa [shortTail, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_X, coeff_C,
        hz0,hz1,hz2,hz4,hz6,hz8,hz16] using ha'
    · have hu : j≤16 := by omega
      interval_cases j <;> simp [shortTail, coeff_add, coeff_X_pow,
        coeff_X, coeff_C, h1,h3,h5,h7,h9,h10,h11,h12,h13,h14,h15,h16]

  have exclude_eight {f g : (ZMod 2)[X]}
      (hf : (f-X^32).natDegree=16) (hg : (g-X^32).natDegree=16)
      (df : f.derivative=1) (dg : g.derivative=1)
      (sf : ∀ j∈f.support, 0<j → D 5 8 j ≤ 32*8)
      (sg : ∀ j∈g.support, 0<j → D 5 8 j ≤ 32*8)
      (he : f.comp f=g.comp g) : (f-g).natDegree ≠ 8 := by
    have recover (p : (ZMod 2)[X]) (hp : (p-X^32).natDegree=16) (dp : p.derivative=1)
        (sp : ∀ j∈p.support, 0<j → D 5 8 j ≤ 32*8) :
        (p.comp p).coeff 64 + (p.comp p).coeff 144 = p.coeff 8 := by
      have shape := short_of_conditions hp dp sp
      exact (congrArg (fun t : (ZMod 2)[X] => (t.comp t).coeff 64+(t.comp t).coeff 144) shape).trans
          (coeff_eight_shortTail ..)
    apply degree_excluded_of_equal_coeff (by decide)
    rw [←recover f hf df sf, ←recover g hg dg sg, he]

  have tall_of_conditions {f : (ZMod 2)[X]} (hf : (f-X^32).natDegree=24)
      (hs : ∀ j∈f.support, Odd j → j≤22) :
      ∃ r : (ZMod 2)[X], f=X^32+X^24+r ∧ r.natDegree≤22 := by
    let q := f-X^32
    have hq : q.natDegree=24 := hf
    refine ⟨q-X^24, by dsimp [q]; ring, ?_⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases ha : n=23
    · subst n
      have hz : f.coeff 23=0 := by
        by_contra! hh
        have := hs _ (mem_support_iff.mpr hh) (by decide : Odd 23)
        omega
      simp [q,coeff_sub,coeff_X_pow,hz]
    by_cases ha' : n=24
    · subst n
      rw [binary_head (by decide : 24≠0) hq]
      simp [coeff_X_pow]
    · have hz : q.coeff n=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz,coeff_X_pow,ha']

  have exclude_twenty_two {f g : (ZMod 2)[X]}
      (hf : (f-X^32).natDegree=24) (hg : (g-X^32).natDegree=24)
      (sf : ∀ j∈f.support, Odd j → j≤22) (sg : ∀ j∈g.support, Odd j → j≤22)
      (he : f.comp f=g.comp g) : (f-g).natDegree ≠ 22 := by
    obtain ⟨r,hr,hrd⟩ := tall_of_conditions hf sf
    obtain ⟨s,hs,hsd⟩ := tall_of_conditions hg sg
    apply degree_excluded_of_equal_coeff (by decide)
    rw [←coeff_684 hr hrd, ←coeff_684 hs hsd, he]

  have small_sparse_affine {b : ℕ} {p : (ZMod 2)[X]} (hb : b ≤ 4) (hd : p.derivative = 1)
      (hs : ∀ j ∈ p.support, 0 < j → (∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) :
      ∀ j ∈ p.support, 0 < j → ∃ r : ℕ, j = 2^r := by
    intro j hj hpos
    by_contra! h
    have hbound := hs j hj hpos h
    have hnz := mem_support_iff.mp hj
    have changeCoeff (i : ℕ) := congrArg (fun t : (ZMod 2)[X] => t.coeff i) hd
    have hbig : j ≤ 5 := by omega
    interval_cases j
    · exact h 0 rfl
    · exact h 1 rfl
    · have hx := changeCoeff 2
      norm_num [coeff_derivative] at hx
      exact hnz (by simpa [coeff_one,show (3:ZMod 2)=1 by decide] using hx)
    · exact h 2 rfl
    · have hx := changeCoeff 4
      norm_num [coeff_derivative] at hx
      exact hnz (by simpa [coeff_one,show (5:ZMod 2)=1 by decide] using hx)

  have exact_support {b : ℕ} {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hb : 0 < b) (hbn : b < 32)
      (hdeg : (f-g).natDegree = b) (he : f.comp f = g.comp g) :
      ∀ j ∈ f.support, 0 < j → D 5 b j ≤ 32*b := by
    intro j hj hp
    have pow (i : ℕ) (hi : 0 < i) := power_difference_degree (k:=5) hf hg hdeg hb hbn hi
    have hl := index_le_comp_difference (k:=5) hb hbn pow f hp hj
    rw [he,←sub_comp,natDegree_comp,hg.1,←natDegree_neg (g-f),neg_sub,hdeg,Nat.mul_comm b 32] at hl
    exact hl

  have ordered_collision {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hfd : f.derivative ≠ 0) (hgd : g.derivative ≠ 0)
      (he : f.comp f = g.comp g) (hord : (g-X^32).natDegree ≤ (f-X^32).natDegree) :
      (f-g).natDegree = 0 := by
    by_contra hn
    let b := (f-g).natDegree
    have hb : 0 < b := Nat.pos_of_ne_zero hn
    have hng : (g-f).natDegree = b := by rw [←natDegree_neg (g-f),neg_sub]
    let u := f-X^32
    let v := g-X^32
    have hfu : f = X^32+u := by dsimp [u]; ring
    have hgv : g = X^32+v := by dsimp [v]; ring
    have hv : 0 < v.natDegree := by
      by_contra! hl
      have hh := eq_C_of_natDegree_eq_zero (show v.natDegree = 0 by omega)
      apply hgd
      rw [hgv,hh,derivative_add,derivative_C,add_zero,derivative_pow]
      norm_num [derivative_X]
      decide
    have hu : u.natDegree < 32 := hf.natDegree_sub_X_pow (by decide)
    have hbn : b < 32 := hf.natDegree_sub_lt (by decide) hg
    have hfsp := exact_support hf hg hb hbn rfl he
    have hgsp := exact_support hg hf hb hbn hng he.symm
    rcases tail_patterns (k:=5) hf hg hfu hgv he hb rfl hv hord hu with
      ⟨hl,heq,po⟩ | ⟨hl,heq,po⟩
    · exact lower_empty hv hl hbn po
    · have pair := higher_good hb hl (hord.trans_lt hu) po
      have hsma (hsmall : b ≤ 4) : False := by
        have hder := small_derivative_one (k:=5) hf hg (b:=b) rfl hb (by norm_num; omega) hfd he
        have aff (p : (ZMod 2)[X]) (hp : p.derivative=1)
            (hs : ∀ j ∈ p.support, 0 < j → D 5 b j ≤ 32*b) :
            ∀ j ∈ p.support, 0 < j → ∃ s : ℕ, j = 2^s :=
          small_sparse_affine hsmall hp (fun j hj hpos =>
            (restrict_support_index (n:=32) hb hbn hpos (hs j hj hpos)).2)
        exact hn (affine_additive_rigidity (aff f hder.1 hfsp) (aff g hder.2 hgsp) he)
      rcases pair with h | h | h | ⟨h,hv'⟩ | ⟨h,hv'⟩
      · exact hsma (by omega)
      · exact hsma (by omega)
      · exact hsma (by omega)
      · have hder := small_derivative_one (k:=5) hf hg (b:=b) rfl hb (by norm_num; omega) hfd he
        exact exclude_eight (heq.trans hv') hv' hder.1 hder.2 (h ▸ hfsp) (h ▸ hgsp) he h
      · have oddSp (p : (ZMod 2)[X]) (hs : ∀ j ∈ p.support, 0 < j → D 5 b j ≤ 32*b) :
            ∀ j ∈ p.support, Odd j → j ≤ 22 := by
          intro j hj ho
          have hpos : 0 < j := by obtain ⟨m,hm⟩ := ho; omega
          have hh := (restrict_support_index (n:=32) hb hbn hpos (hs j hj hpos)).1 ho
          omega
        exact exclude_twenty_two (heq.trans hv') hv' (oddSp f hfsp) (oddSp g hgsp) he h

  /- Equal second iterates in separable degree 32 differ at most by a constant. -/
  have degree32_separable {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hfd : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
      (f-g).natDegree = 0 := by
    have hgd : g.derivative ≠ 0 := fun hh =>
      hfd (collision_derivative_zero (by rw [hf.1]; decide) he.symm hh)
    rcases Nat.le_total (g-X^32).natDegree (f-X^32).natDegree with h | h
    · exact ordered_collision hf hg hfd hgd he h
    · rw [←natDegree_neg (f-g),neg_sub]
      exact ordered_collision hg hf hgd hfd he.symm h

  /- The peak classification alone bounds a collision by eight unless the
  684th coefficient already distinguishes the inputs. This bound allows
  inseparable inputs provided their post-leading tails are not constant. -/
  have lifted_bound_ordered {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hg' : 0 < (g-X^32).natDegree)
      (he : f.comp f=g.comp g) (hord : (g-X^32).natDegree ≤ (f-X^32).natDegree) :
      (f-g).natDegree ≤ 8 := by
    by_contra! hlarge
    let b := (f-g).natDegree
    let u := f-X^32
    let v := g-X^32
    have hb : 0<b := by dsimp [b]; omega
    have hbn : b<32 := hf.natDegree_sub_lt (by decide) hg
    have hu : u.natDegree<32 := hf.natDegree_sub_X_pow (by decide)
    have hfu : f=X^32+u := by dsimp [u]; ring
    have hgv : g=X^32+v := by dsimp [v]; ring
    rcases tail_patterns (k:=5) hf hg hfu hgv he hb (b:=b) rfl hg' hord hu with
      ⟨hl,_,hlo⟩ | ⟨hl,huv,hhi⟩
    · exact lower_empty hg' hl hbn hlo
    · have hpair := higher_good hb hl (hord.trans_lt hu) hhi
      have hh : b=22 ∧ v.natDegree=24 := by
        change 8 < b at hlarge
        rcases hpair with h | h | h | ⟨h,_⟩ | h <;> first | exact h | omega
      obtain ⟨hb22,hv⟩ := hh
      have hgb : (g-f).natDegree = b := by rw [←natDegree_neg (g-f),neg_sub]
      have oddSp {p q : (ZMod 2)[X]} (hp : IsMonicOfDegree p 32) (hq : IsMonicOfDegree q 32)
          (hd : (p-q).natDegree=b) (hee : p.comp p=q.comp q) :
          ∀ j∈p.support, Odd j → j≤22 := by
        intro j hj ho
        have pos : 0<j := by obtain ⟨x,hx⟩ := ho; omega
        have hs := exact_support hp hq hb hbn hd hee j hj pos
        exact hb22 ▸ (restrict_support_index (n:=32) hb hbn pos hs).1 ho
      exact exclude_twenty_two (huv.trans hv) hv (oddSp hf hg rfl he)
        (oddSp hg hf hgb he.symm) he hb22

  have lifted_bound {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hf' : 0 < (f-X^32).natDegree)
      (hg' : 0 < (g-X^32).natDegree) (he : f.comp f=g.comp g) :
      (f-g).natDegree ≤ 8 := by
    rcases Nat.le_total (g-X^32).natDegree (f-X^32).natDegree with h | h
    · exact lifted_bound_ordered hf hg hg' he h
    · rw [←natDegree_neg (f-g),neg_sub]
      exact lifted_bound_ordered hg hf hf' he.symm h

  have lifted_iterates {f g : (ZMod 2)[X]} (s : ℕ) (h : f.comp f = g.comp g) :
      (f^(2^s)).comp (f^(2^s)) = (g^(2^s)).comp (g^(2^s)) := by
    induction s with
    | zero => simpa using h
    | succ s ih => rw [pow_succ,pow_mul,pow_mul,sqComp_square,sqComp_square,ih]

  /- Lift a putative smaller-degree collision to degree 32 by Frobenius.
  The bound eight then descends to four, where the original separable pair
  consists of affine additive polynomials. -/
  have lower_separable {k s : ℕ} (hk : 0<k) (hs : 0<s)
      (scale : 2^k*2^s=32) {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f (2^k))
      (hg : IsMonicOfDegree g (2^k)) (df : f.derivative ≠ 0)
      (he : f.comp f = g.comp g) : (f-g).natDegree = 0 := by
    let b := (f-g).natDegree
    by_contra hbad
    have hb : 0<b := Nat.pos_of_ne_zero hbad
    have hbn : b<2^k := hf.natDegree_sub_lt (by positivity) hg
    have dg : g.derivative ≠ 0 := fun h =>
      df (collision_derivative_zero (by rw [hf.1]; positivity) he.symm h)
    have tail (p : (ZMod 2)[X]) (hp : p.derivative≠0) : 0<(p-X^(2^k)).natDegree := by
      by_contra! h
      have hc := eq_C_of_natDegree_eq_zero (show (p-X^(2^k)).natDegree=0 by omega)
      have eqp : p=X^(2^k)+C ((p-X^(2^k)).coeff 0) := by rw [←hc]; ring
      apply hp
      rw [eqp,derivative_add,derivative_C,add_zero]
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      rw [pow_succ,pow_mul,derivative_pow]
      simp
      left
      decide
    have lift (p : (ZMod 2)[X]) (hp : p.derivative≠0) : 0<(p^(2^s)-X^32).natDegree := by
      rw [←scale,pow_mul,←sub_pow_char_pow,natDegree_pow]
      exact Nat.mul_pos (by positivity) (tail p hp)
    have hB := lifted_bound (scale ▸ hf.pow (2^s)) (scale ▸ hg.pow (2^s))
      (lift f df) (lift g dg) (lifted_iterates s he)
    rw [←sub_pow_char_pow, natDegree_pow] at hB
    change 2^s*b≤8 at hB
    have hs2 : 2≤2^s := Nat.le_self_pow hs.ne' 2
    have h2b := Nat.mul_le_mul_right b hs2
    have hsmall : b≤4 := by omega
    have hhalf : 2*b≤2^k := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_right h (show 0<2^s by positivity)
      rw [scale] at hh
      have heq : 2*b*2^s=2*(2^s*b) := by ring
      omega
    have dd := small_derivative_one hf hg rfl hb hhalf df he
    have aff {p q : (ZMod 2)[X]} (hp : IsMonicOfDegree p (2^k)) (hq : IsMonicOfDegree q (2^k))
        (hd : (p-q).natDegree=b) (he' : p.comp p=q.comp q) (dp : p.derivative=1) :
        ∀ j∈p.support, 0<j → ∃ r : ℕ, j=2^r :=
      small_sparse_affine hsmall dp (fun j hj hj' =>
        (collision_support hb hbn hq.1 hd he'
          (fun _ hi => power_difference_degree hp hq hd hb hbn hi) hj' hj).2)
    have hgb : (g-f).natDegree=b := by rw [←natDegree_neg (g-f),neg_sub]
    exact hbad (affine_additive_rigidity (aff hf hg rfl he dd.1) (aff hg hf hgb he.symm dd.2) he)

  let collisionAt (n : ℕ) := ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n →
    IsMonicOfDegree g n → f.comp f=g.comp g → (f-g).natDegree=0

  have descend_to (n : ℕ) (hn : 0<n)
      (hsep : ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n → IsMonicOfDegree g n →
        f.derivative≠0 → f.comp f=g.comp g → (f-g).natDegree=0)
      (ih : collisionAt (n/2)) : collisionAt n := by
    intro f g hf hg he
    by_cases hd : f.derivative=0
    · apply inseparable_descent hn ⟨hf.2,hf.1⟩ ⟨hg.2,hg.1⟩ he hd
      exact fun u hu v hv h => ih u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ h
    · exact hsep f g hf hg hd he

  /- The complete collision classifications, including the inseparable inputs. -/
  have through_degree32 :
      ∀ n ∈ [4,8,16,32], ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n →
        IsMonicOfDegree g n → f.comp f = g.comp g → (f-g).natDegree=0 := by
    have base : collisionAt 2 := fun _ _ hf hg he => quadraticCollision hf hg he
    have four := descend_to 4 (by decide)
      (fun _ _ hf hg hdf he => lower_separable (k:=2) (s:=3) (by decide) (by decide) (by decide) hf hg hdf he) base
    have eight := descend_to 8 (by decide)
      (fun _ _ hf hg hdf he => lower_separable (k:=3) (s:=2) (by decide) (by decide) (by decide) hf hg hdf he) four
    have sixteen := descend_to 16 (by decide)
      (fun _ _ hf hg hdf he => lower_separable (k:=4) (s:=1) (by decide) (by decide) (by decide) hf hg hdf he) eight
    have thirtyTwo := descend_to 32 (by decide)
      (fun _ _ hf hg hdf he => degree32_separable hf hg hdf he) sixteen
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact four
    · exact eight
    · exact sixteen
    · exact thirtyTwo
  exact through_degree32

set_option maxHeartbeats 8000000 in
/-- The even-degree fiber count of @darylmartis in the merged parent reduction, localized
to the one degree whose collision classification is supplied. Its special
pairs are the two constant translates of X+A(X²+X). -/
theorem even_image_of_classification (k₀ : ℕ)
    (hc : ∀ f g : (ZMod 2)[X], IsMonicOfDegree f (2*(k₀+1)) →
      IsMonicOfDegree g (2*(k₀+1)) → f.comp f=g.comp g → (f-g).natDegree=0) :
    OMA.S_oeis_a350520.a (2*(k₀+1)) = 2^(2*(k₀+1))-2^k₀ := by
  let dom (n : ℕ) : Set (ZMod 2)[X] := {f | f.Monic ∧ f.natDegree = n}
  let T : (ZMod 2)[X] := X + 1
  let Y : (ZMod 2)[X] := X ^ 2 + X
  let special (n : ℕ) : Set (ZMod 2)[X] := {f | f ∈ dom n ∧ f.comp T = f + 1}

  have dom_card (n : ℕ) : (dom n).ncard = 2 ^ n := by
    change Nat.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} = _
    rw [Nat.card_congr ((monicEquivDegreeLT (R := ZMod 2) n).trans
        (degreeLTEquiv (ZMod 2) n).toEquiv)]
    simp [Nat.card_eq_fintype_card]

  have poly_normal (f : (ZMod 2)[X]) : ∃ a b : (ZMod 2)[X], f = a.comp Y + X * b.comp Y := by
    induction f using Polynomial.recOnHorner with
    | M0 => exact ⟨0, 0, by simp⟩
    | MC p c _ _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      exact ⟨a + C c,b, by simp [add_comp]; ring⟩
    | MX p _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      refine ⟨X * b, a + b, ?_⟩
      simp only [mul_comp, X_comp, add_comp]
      unfold Y
      linear_combination -X * CharTwo.add_self_eq_zero (b.comp (X ^ 2 + X))

  have Y_deg : Y.natDegree = 2 := by
    unfold Y
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp

  have Y_shift : Y.comp T = Y := by
    simp only [Y, pow_comp, X_comp, add_comp, T]
    linear_combination X * CharTwo.add_self_eq_zero (1 : (ZMod 2)[X]) + CharTwo.add_self_eq_zero (1 : (ZMod 2)[X])

  have affine_normal (f : (ZMod 2)[X]) (hf : f.comp T = f + 1) :
      ∃ a : (ZMod 2)[X], f = X + a.comp Y := by
    obtain ⟨a,b,rfl⟩ := poly_normal f
    rw [add_comp, mul_comp, comp_assoc, comp_assoc, Y_shift, X_comp] at hf
    have hb : b.comp Y = 1 := by unfold T at hf; linear_combination hf
    exact ⟨a, by rw [hb, mul_one, add_comm]⟩

  have affine_deg (p : (ZMod 2)[X]) (hp : p.natDegree ≠ 0) :
      (X + p.comp Y).natDegree = 2 * p.natDegree := by
    have h : (p.comp Y).natDegree = p.natDegree * 2 := by rw [natDegree_comp, Y_deg]
    rw [natDegree_add_eq_right_of_natDegree_lt, h, Nat.mul_comm]
    rw [natDegree_X, h]
    omega

  have affine_pos {f a : (ZMod 2)[X]} {n : ℕ} (hn : 1 < n) (hf : f.natDegree = n)
      (ha : f = X + a.comp Y) : a.natDegree ≠ 0 := by
    intro h
    rw [ha, eq_C_of_natDegree_eq_zero h, C_comp, natDegree_X_add_C] at hf
    omega

  have special_even (n : ℕ) (hn : 0 < n) :
      special (2*n) = (fun a : (ZMod 2)[X] => X + a.comp Y) '' dom n := by
    ext f
    constructor
    · rintro ⟨⟨hm,hd⟩, hs⟩
      obtain ⟨a,ha⟩ := affine_normal f hs
      have hp := affine_pos (by omega) hd ha
      have he := affine_deg a hp
      rw [← ha, hd] at he
      exact ⟨a, ⟨P_monic a (by rintro rfl; simp at hp), by omega⟩, ha.symm⟩
    · rintro ⟨a, ⟨hm, hd⟩, rfl⟩
      have he := affine_deg a (by omega)
      refine ⟨⟨P_monic _ ?_, by simpa [hd] using he⟩, ?_⟩
      · intro h
        change X + a.comp Y = 0 at h
        rw [h, natDegree_zero, hd] at he
        omega
      · change (X + a.comp Y).comp T = X + a.comp Y + 1
        rw [add_comp, comp_assoc, Y_shift, X_comp]
        unfold T
        ring

  have special_even_card (n : ℕ) (hn : 0 < n) :
      (special (2*n)).ncard = 2 ^ n := by
    rw [special_even n hn, Set.InjOn.ncard_image, dom_card]
    intro a _ b _ hab
    exact comp_inj (by rw [Y_deg]; decide) (add_left_cancel hab)

  let sqComp (f : (ZMod 2)[X]) := f.comp f
  let discarded (n : ℕ) : Set (ZMod 2)[X] := {f | f ∈ special n ∧ f.coeff 0 = 1}

  have toggle_dom {n : ℕ} (hn : 0 < n) {f : (ZMod 2)[X]} (hf : f ∈ dom n) : f+1 ∈ dom n := by
    have hd : (f+1).natDegree = n := by
      rw [natDegree_add_eq_left_of_natDegree_lt, hf.2]
      simpa [hf.2]
    exact ⟨P_monic _ (by intro h; rw [h, natDegree_zero] at hd; omega), hd⟩

  have toggle_special {n : ℕ} (hn : 0 < n) {f : (ZMod 2)[X]} (hf : f ∈ special n) :
      f+1 ∈ special n :=
    ⟨toggle_dom hn hf.1, by simp only [add_comp, one_comp, hf.2]⟩

  have toggle_constant (f : (ZMod 2)[X]) : (f+1).coeff 0 = f.coeff 0 + 1 := by simp

  have toggle_sq {n : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ special n) : sqComp (f+1) = sqComp f := by
    have he := congrArg (fun q : (ZMod 2)[X] => q.comp f) hf.2
    simp only [comp_assoc, T, add_comp, X_comp, one_comp] at he
    simp only [sqComp, add_comp, one_comp, he, CharTwo.add_cancel_right]

  have dom_finite (n : ℕ) : (dom n).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [dom_card]; positivity)

  have special_split (n : ℕ) (hn : 0 < n) : (special n).ncard = 2 * (discarded n).ncard := by
    have ho : discarded n ⊆ special n := fun _ h => h.1
    have hf : (special n).Finite := (dom_finite n).subset fun _ h => h.1
    have he : Set.BijOn (fun f : (ZMod 2)[X] => f+1) (discarded n) (special n \ discarded n) := by
      refine ⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩
      · intro f h
        refine ⟨toggle_special hn h.1, ?_⟩
        intro h'
        have := h'.2
        rw [toggle_constant, h.2, CharTwo.add_self_eq_zero] at this
        exact zero_ne_one this
      · intro f h
        have h0 : f.coeff 0 = 0 := by
          have h1 : f.coeff 0 ≠ 1 := fun he => h.2 ⟨h.1, he⟩
          exact (binary _).resolve_right h1
        exact ⟨f+1, ⟨toggle_special hn h.1, by simp [h0]⟩,
          CharTwo.add_cancel_right ..⟩
    have hc := Set.ncard_sdiff_add_ncard_of_subset ho hf
    rw [← he.ncard_eq] at hc
    omega

  have image_representatives (n : ℕ) (hn : 0 < n) :
      sqComp '' dom n = sqComp '' (dom n \ discarded n) := by
    apply Set.Subset.antisymm _ (Set.image_mono (fun _ h => h.1))
    rintro _ ⟨f,hf,rfl⟩
    by_cases ho : f ∈ discarded n
    · refine ⟨f+1, ⟨toggle_dom hn hf, ?_⟩, toggle_sq ho.1⟩
      intro h'
      have := h'.2
      rw [toggle_constant, ho.2, CharTwo.add_self_eq_zero] at this
      exact zero_ne_one this
    · exact ⟨f, ⟨hf,ho⟩, rfl⟩

  have image_card (n : ℕ) (hn : 0 < n)
      (hcoll : ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g →
        f = g ∨ (g = f+1 ∧ f ∈ special n)) :
      (sqComp '' dom n).ncard = 2^n - (discarded n).ncard := by
    have hsub : discarded n ⊆ dom n := fun _ h => h.1.1
    have hinj : Set.InjOn sqComp (dom n \ discarded n) := by
      intro f hf g hg he
      rcases hcoll f hf.1 g hg.1 he with h | ⟨rfl,hs⟩
      · exact h
      · exfalso
        have hf1 : f.coeff 0 ≠ 1 := fun h => hf.2 ⟨hs,h⟩
        have hg1 : f.coeff 0 + 1 ≠ 1 := by
          intro h
          exact hg.2 ⟨toggle_special hn hs, (toggle_constant f).trans h⟩
        exact hg1 (by rw [(binary _).resolve_right hf1, zero_add])
    rw [image_representatives _ hn, hinj.ncard_image, Set.ncard_sdiff' hsub (dom_finite n), dom_card]

  let collision (n : ℕ) := ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g →
    f = g ∨ (g = f+1 ∧ f ∈ special n)

  have collision_of_constant (n : ℕ) (hn : 0 < n)
      (hc : ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g → (g-f).natDegree = 0) :
      collision n := by
    intro f hf g hg he
    have h := eq_C_of_natDegree_eq_zero (hc f hf g hg he)
    rcases binary ((g-f).coeff 0) with h0 | h1
    · rw [h0, C_0] at h
      exact Or.inl (sub_eq_zero.mp h).symm
    · rw [h1, C_1] at h
      have hgf : g = f+1 := by linear_combination h
      refine Or.inr ⟨hgf, hf, ?_⟩
      apply comp_inj (show 0 < f.natDegree by rw [hf.2]; exact hn)
      rw [hgf] at he
      change f.comp f = (f+1).comp (f+1) at he
      rw [add_comp, one_comp] at he
      change (f.comp T).comp f = (f+1).comp f
      have hT : T.comp f = f+1 := by simp [T,add_comp]
      rw [comp_assoc, hT, add_comp, one_comp, he, CharTwo.add_cancel_right]

  have even_count (k : ℕ) (h : collision (2*(k+1))) :
      (sqComp '' dom (2*(k+1))).ncard = 2^(2*(k+1)) - 2^k := by
    have hs := special_split (2*(k+1)) (by omega)
    rw [special_even_card (k+1) (by omega), pow_succ] at hs
    rw [image_card _ (by omega) h]
    omega

  apply even_count
  apply collision_of_constant _ (by omega)
  exact fun f hf g hg he => hc g f ⟨hg.2,hg.1⟩ ⟨hf.2,hf.1⟩ he.symm

/-- The number of distinct second iterates of monic binary degree-32 inputs. -/
theorem image_count_32 : OMA.S_oeis_a350520.a 32 = 4294934528 := by
  have h := even_image_of_classification 15 (through_degree32 32 (by decide))
  exact h.trans (by decide)

/-- Exclude a collision of sparse polynomials of the form X plus a polynomial
in X². Their formal derivatives are both one. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2^k) → IsMonicOfDegree g (2^k) →
    ∀ b : ℕ, (f-g).natDegree = b → 0 < b → b < 2^k →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b)) → f.derivative = 1 → g.derivative = 1 →
    f.comp f ≠ g.comp g

/-- Exclude collisions with a nonconstant derivative. It suffices to consider
sparse pairs whose difference has degree strictly greater than half the degree. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2^k) → IsMonicOfDegree g (2^k) →
    ∀ b : ℕ, (f-g).natDegree = b → b < 2^k → 2^k < 2*b →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b)) → f.derivative ≠ 0 →
    ¬(f.derivative = 1 ∧ g.derivative = 1) → f.comp f ≠ g.comp g

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H2 := by
  intro hone hlarge k hk f g hfm hfn hgm hgn hdn he
  by_cases hsmall : k < 6
  · have hmax : k ≤ 5 := by omega
    have hs : 2^k ∈ [4,8,16,32] := by interval_cases k <;> decide
    exact through_degree32 (2^k) hs f g ⟨hfn,hfm⟩ ⟨hgn,hgm⟩ he
  have hk6 : 6 ≤ k := by omega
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
  · exact hone k hk6 f g hf hg b rfl hb hbn both hu.1 hu.2 he
  · have hgt : 2^k < 2*b := Nat.lt_of_not_ge (fun hhalf =>
      hu (small_derivative_one hf hg rfl hb hhalf hdn he))
    exact hlarge k hk6 f g hf hg b rfl hbn hgt both hdn hu he

end OMA.R_oeis_a350520_R1_H2_R1
