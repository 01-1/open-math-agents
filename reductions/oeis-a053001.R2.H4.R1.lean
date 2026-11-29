import OMAReductions.R_oeis_a053001_R2

-- Credit: @anuragbhatnagar
namespace OMA.R_oeis_a053001_R2_H4_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-! H1 is a finite bit-length certificate. H2 and H3 are independently estimable smaller-factor sums. H4 bounds only the total excess of unusually negative Möbius windows at four pairs per scale. The optional theorem four_shifts_suffice derives H4 from signed correlations over four distinct shifts. The main theorem transfers the one-sided bound into von Mangoldt mass on every square. -/

def H1 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N → N+1 < 2^22400 →
    let K : ℕ := (N.log2+2)^2
    let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
    let j (a : ℕ × ℕ) := Nat.log 2 (a.2^K/a.1^K)
    7*(∑ k ∈ C, ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
      (liouville a.2*(j a:ℤ)+max (liouville a.2) 0)) ≤ 20*(N:ℤ)*K

def H2 : Prop :=
  ∀ N : ℕ, 2^22400 ≤ N+1 →
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
        (liouville a.1:ℝ)*((Real.log a.2-Real.log a.1)/2)) ≤ 21*(N:ℝ)/8

def H3 : Prop :=
  ∀ n : ℕ, 2^22400 ≤ n →
    11*(n:ℝ)/6 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2),
      ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11),
        (moebius p.1:ℝ)*Real.log p.2

def H4 : Prop :=
  ∀ s : ℕ, 2240 ≤ s →
    let K := s+1
    let u := (19*K+3)/4
    let v := (43*K+5)/6
    let w := (42*K+4)/5
    let test (lo hi : ℕ) : Prop :=
      let i := 20*K-lo
      let t := 2^(10*s-hi-s/20)
      let W (b : ℕ) : ℤ := ∑ j ∈ range t, moebius (b+j+1)
      1024*(K:ℝ)*(∑ b ∈ Ico (2^(11*s)) (2^i),
        max (-(W b:ℝ)-2*((t:ℝ)/(256*(i:ℝ)^2))) 0) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)
    test 0 u ∧ test u v ∧ test v w ∧ test w (9*K)

theorem band_majorant (j : ℕ) (hj : 17 ≤ j) : 128*(j+1) ≤ 2^(j-5) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-5=(j-5)+1 by omega, pow_succ]
    omega

theorem K_bound {s : ℕ} (hs : 2240 ≤ s) : s+1 ≤ 2^(s/128-5) :=
  (show s+1 ≤ 128*(s/128+1) by omega).trans (band_majorant _ (by omega))

theorem one_window (u a : ℝ) (ha : 0 ≤ a) :
    a^3*max (u-2*a) 0 ≤ (max (u-a) 0)^4 := by
  by_cases hu : u ≤ 2*a
  · rw [max_eq_right (by linarith : u-2*a ≤ 0),mul_zero]
    positivity
  · have ha' : 0 ≤ u-a := by linarith
    rw [max_eq_left (by linarith : 0 ≤ u-2*a),max_eq_left ha',pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ ha (by linarith) 3) (by linarith)
      (by linarith) (pow_nonneg ha' 3)

theorem clipped_moment (I : Finset ℕ) (u : ℕ → ℝ) {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c) :
    (∑ i ∈ I, max (u i-2*(T/c)) 0)*T^3 ≤ c^3*∑ i ∈ I,(max (u i-T/c) 0)^4 := by
  have h := sum_le_sum (s := I) (fun i _ => one_window (u i) (T/c) (div_pos hT hc).le)
  rw [← mul_sum] at h
  have x := mul_le_mul_of_nonneg_left h (pow_nonneg hc.le 3)
  rwa [← mul_assoc,← mul_pow, show c*(T/c)=T by field_simp,mul_comm (T^3)] at x

theorem transfer {K c T C X D M : ℝ} (hk : 0 ≤ K) (ht : 0 < T) (hc : 0 ≤ c)
    (smoothing : D*T^3 ≤ c^3*M)
    (moment : M ≤ C*T^2)
    (scale : 1024*K*c^3*C ≤ X*T^2) :
    1024*K*D ≤ X*T := by
  have b := mul_le_mul_of_nonneg_left moment (pow_nonneg hc 3)
  have m := mul_le_mul_of_nonneg_left (smoothing.trans b) (show 0 ≤ 1024*K by positivity)
  have s := mul_le_mul_of_nonneg_right scale (pow_nonneg ht.le 2)
  apply le_of_mul_le_mul_right (a := T^3) _ (pow_pos ht 3)
  nlinarith only [m,s]

theorem translate_one (f : ℕ → ℤ) (X N : ℕ) :
    (∑ j ∈ range N, f (X+j+1))-(∑ j ∈ range N, f (X+j)) = f (X+N)-f X := by
  rw [← sum_sub_distrib]
  simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun j => f (X+j)) N

theorem translate_bound (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (X N u : ℕ) :
    |(∑ j ∈ range N, f (X+j+u))-(∑ j ∈ range N, f (X+j))| ≤ 2*(u:ℤ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have step : (∑ j ∈ range N, f (X+j+(u+1)))-(∑ j ∈ range N, f (X+j+u)) =
        f (X+u+N)-f (X+u) := by
      simpa only [show ∀ j, X+j+(u+1)=X+u+j+1 by intro j; omega,
        show ∀ j, X+j+u=X+u+j by intro j; omega] using translate_one f (X+u) N
    have one : |f (X+u+N)-f (X+u)| ≤ 2 := (abs_sub _ _).trans (by linarith only [hf (X+u+N),hf (X+u)])
    calc
      _ ≤ |(∑ j ∈ range N, f (X+j+(u+1)))-(∑ j ∈ range N, f (X+j+u))|+
          |(∑ j ∈ range N, f (X+j+u))-(∑ j ∈ range N, f (X+j))| := abs_sub_le _ _ _
      _ ≤ _ := by rw [step]; push_cast; linarith only [ih,one]

theorem weighted_shifts (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (X N h : ℕ) :
    |(∑ u ∈ range h, ∑ j ∈ range N, f (X+j+u))-(h:ℤ)*(∑ j ∈ range N, f (X+j))| ≤
      2*(h:ℤ)^2 := by
  rw [show (h:ℤ)*(∑ j ∈ range N, f (X+j)) = ∑ _u ∈ range h, ∑ j ∈ range N, f (X+j) by simp]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _u ∈ range h, 2*(h:ℤ) := by
      apply sum_le_sum
      intro u hu
      exact (translate_bound f hf X N u).trans (by
        have b : (u:ℤ) ≤ h := by exact_mod_cast (mem_range.mp hu).le
        linarith)
    _ = _ := by simp; ring

theorem right_le_left {x h u v : ℕ} (hu : 0 < u) (uv : u < v) (width : h*u ≤ x) :
    (x+h)/v ≤ x/u := by
  have hv : 0 < v := by omega
  have wide := (Nat.le_div_iff_mul_le hu).mpr width
  have low := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (x/u))
  change x < (x/u+1)*u at low
  by_contra! bad
  have high := (Nat.le_div_iff_mul_le hv).mp (show x/u+1 ≤ (x+h)/v by omega)
  have step := Nat.mul_le_mul_left (x/u+1) (show u+1 ≤ v by omega)
  rw [Nat.mul_succ] at step
  omega

theorem abs_mobius (n : ℕ) : |moebius (n+1)| ≤ 1 := by
  rcases moebius_eq_or (n+1) with h|h|h <;> simp [h]

theorem length_budget (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    m* (Ioc ((n-1)^2/m) (n^2/m)).card ≤ 3*n := by
  rw [Nat.card_Ioc,Nat.mul_sub]
  have lower := Nat.mod_add_div ((n-1)^2) m
  have upper := Nat.mod_add_div (n^2) m
  have rem := Nat.mod_lt ((n-1)^2) hm
  have eq : n-1+1=n := by omega
  have e := congrArg (fun j : ℕ => j^2) eq
  have geom : (n-1)^2+2*n=n^2+1 := by nlinarith only [eq,e]
  omega

theorem explicit_scale (n : ℕ) (hn : 2^22400 ≤ n) :
    let s := n.log2/10
    2240 ≤ s ∧ 2^(10*s) ≤ n ∧ n < 2^(10*(s+1)) := by
  let s := n.log2/10
  have pn : 0 < n := (show 0 < 2^22400 from pow_pos (by decide) _).trans_le hn
  have lb := Nat.log2_self_le pn.ne'
  have ub := Nat.lt_log2_self (n:=n)
  have sz := (Nat.le_log2 pn.ne').mpr hn
  exact ⟨by omega,
    (Nat.pow_le_pow_right (by decide) (show 10*s ≤ n.log2 by dsimp [s]; omega)).trans lb,
    ub.trans_le (Nat.pow_le_pow_right (by decide) (show n.log2+1 ≤ 10*(s+1) by dsimp [s]; omega))⟩

theorem four_group_charge {K T Q D d n τ : ℝ} (hk : 0 ≤ K) (ht : 0 < T) (hn : 0 ≤ n)
    (edge : 100000*K*Q*T ≤ n) (normal : 8192*K^2*τ ≤ T) (tail : 1024*K*D ≤ n*T)
    (raw : T*d ≤ 2*Q*T^2+40*n*K*τ+D) : 160*K*d ≤ n := by
  apply le_of_mul_le_mul_right (a := T) _ ht
  have b := mul_le_mul_of_nonneg_left raw (show 0 ≤ 160*K by positivity)
  have e := mul_le_mul_of_nonneg_right edge ht.le
  have c := mul_le_mul_of_nonneg_left normal hn
  nlinarith only [b,e,c,tail,mul_nonneg hn ht.le]

theorem log_sandwich {b d : ℕ} (hd : 0 < d) (hdb : d ≤ b) (K : ℕ) (c : ℝ) :
    (K:ℝ)*(c*(Real.log b-Real.log d)) ≤
      Real.log 2*(c*(Nat.log 2 (b^K/d^K):ℕ) + max c 0) := by
  let j := Nat.log 2 (b^K/d^K)
  have hp := pow_pos hd K
  have hpos := Nat.div_pos (Nat.pow_le_pow_left hdb K) hp
  have lo : 2^j*d^K ≤ b^K :=
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hi : b^K < 2^(j+1)*d^K :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have dlo : (2:ℝ)^j*(d:ℝ)^K ≤ (b:ℝ)^K := by exact_mod_cast lo
  have dhi : (b:ℝ)^K ≤ (2:ℝ)^(j+1)*(d:ℝ)^K := by exact_mod_cast hi.le
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hd.trans_le hdb
  have L := Real.log_le_log (by positivity) dlo
  have H := Real.log_le_log (by positivity) dhi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at L
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_add,Nat.cast_one] at H
  change _ ≤ Real.log 2*(c*(j:ℝ)+max c 0)
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc]
    nlinarith only [mul_le_mul_of_nonneg_left H hc]
  · rw [max_eq_right hc]
    nlinarith only [mul_le_mul_of_nonpos_left L hc]

theorem upper_finite (N : ℕ) (hN : 10^12 ≤ N)
    (test : let K : ℕ := (N.log2+2)^2
            let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
            let j (a : ℕ × ℕ) := Nat.log 2 (a.2^K/a.1^K)
            7*(∑ k ∈ C, ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
                (liouville a.2*(j a:ℤ)+max (liouville a.2) 0)) ≤ 20*(N:ℤ)*K) :
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
        (liouville a.2:ℝ)*((Real.log a.2-Real.log a.1)/2)) ≤ N := by
  let K : ℕ := (N.log2+2)^2
  let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
  let P (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1<a.2)
  let j (a : ℕ × ℕ) := Nat.log 2 (a.2^K/a.1^K)
  let w (a : ℕ × ℕ) := (liouville a.2:ℝ)*((Real.log a.2-Real.log a.1)/2)
  let z (a : ℕ × ℕ) : ℤ := liouville a.2*(j a:ℤ)+max (liouville a.2) 0
  have each (k) (hk : k ∈ C) (a) (ha : a ∈ P k) : 2*(K:ℝ)*w a ≤ Real.log 2*(z a:ℝ) := by
    obtain ⟨hp,lt⟩ := mem_filter.mp ha
    obtain ⟨prod,kn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd : 0 < a.1 := by
      by_contra! hz
      change a.1*a.2=k at prod
      rw [show a.1=0 by omega,zero_mul] at prod
      omega
    have h := log_sandwich hd lt.le K (liouville a.2:ℝ)
    dsimp [w,z,j]
    push_cast
    linarith only [h]
  have h := sum_le_sum (s:=C) (fun k hk => sum_le_sum (each k hk))
  simp only [←mul_sum] at h
  have test' : 7*(∑ k ∈ C, ∑ a ∈ P k, (z a:ℝ)) ≤ 20*(N:ℝ)*K := by
    exact_mod_cast test
  have logpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have r := mul_le_mul_of_nonneg_left test' logpos
  have b := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ 20*(N:ℝ)*K by positivity)
  have pos : 0 < (K:ℝ) := by dsimp [K]; positivity
  change (∑ k ∈ C, ∑ a ∈ P k, w a) ≤ N
  apply le_of_mul_le_mul_left (a := (K:ℝ)) _ pos
  nlinarith only [h,r,b]

theorem same_power_base {N p e f : ℕ} (hN : 3 ≤ N) (hp : 2 ≤ p)
    (a : p^e ∈ Ioo (N^2) ((N+1)^2)) (b : p^f ∈ Ioo (N^2) ((N+1)^2)) : p^e=p^f := by
  have cell : (N+1)^2 ≤ 2*N^2 := by nlinarith only [hN,Nat.mul_le_mul_left N hN]
  have impossible {r s : ℕ} (rs : r<s) (hr : N^2<p^r) (hs : p^s<(N+1)^2) : False := by
    have d := Nat.pow_le_pow_right (show 0<p by omega) (show r+1 ≤ s by omega)
    rw [pow_succ] at d
    have c := Nat.mul_le_mul_left (p^r) hp
    omega
  obtain ⟨al,au⟩ := mem_Ioo.mp a
  obtain ⟨bl,bu⟩ := mem_Ioo.mp b
  rcases lt_trichotomy e f with lt|eq|gt
  · exact (impossible lt al bu).elim
  · rw [eq]
  · exact (impossible gt bl au).elim

theorem omitted_mass (N : ℕ) (hN : 3 ≤ N) :
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => ¬k.Coprime 30), Λ k) ≤ 930 := by
  classical
  let C := (Ioo (N^2) ((N+1)^2)).filter (fun k => ¬k.Coprime 30)
  let P := C.filter (fun k => Λ k ≠ 0)
  have repre (k : {k // k ∈ P}) : ∃ p e : ℕ, p.Prime ∧ e ≠ 0 ∧ p^e=k.val ∧ p≤30 := by
    obtain ⟨hc,nz⟩ := mem_filter.mp k.property
    obtain ⟨_,bad⟩ := mem_filter.mp hc
    obtain ⟨p,e,pp,pe,eq⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp nz)
    have non : ¬p.Coprime 30 := by intro cp; apply bad; rw [← eq]; exact cp.pow_left e
    have div : p ∣ 30 := by simpa only [pp.coprime_iff_not_dvd,not_not] using non
    exact ⟨p,e,pp,by omega,eq,Nat.le_of_dvd (by decide) div⟩
  choose p e pp pe repr upper using repre
  have count : P.card ≤ 31 := by
    rw [← card_attach (s:=P),← card_range 31]
    apply card_le_card_of_injOn p (fun k _ => mem_range.mpr (by have := upper k; omega))
    intro k _ l _ eq
    have a := (mem_filter.mp (mem_filter.mp k.property).1).1
    have b := (mem_filter.mp (mem_filter.mp l.property).1).1
    have ea : p k^e k=k.val := repr k
    have eb : p k^e l=l.val := by rw [eq,repr l]
    have z := same_power_base hN (pp k).two_le (by rwa [ea]) (by rwa [eb])
    exact Subtype.ext (ea.symm.trans (z.trans eb))
  have each (k) (hk : k ∈ P) : Λ k ≤ 30 := by
    let z : {k // k ∈ P} := ⟨k,hk⟩
    have h : Λ k=Real.log (p z:ℝ) := by
      rw [← show p z^e z=k from repr z,vonMangoldt_apply_pow (pe z),vonMangoldt_apply_prime (pp z)]
    have b : (p z:ℝ) ≤ 30 := by exact_mod_cast upper z
    exact h.le.trans ((Real.log_le_sub_one_of_pos (show 0<(p z:ℝ) by exact_mod_cast (pp z).pos)).trans (by linarith))
  have eq : (∑ k ∈ P, Λ k)=∑ k ∈ C, Λ k :=
    sum_filter_of_ne (fun _ _ h => h)
  change (∑ k ∈ C, Λ k) ≤ _
  rw [← eq]
  have u := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at u
  have cnt : (P.card:ℝ) ≤ 31 := by exact_mod_cast count
  linarith

theorem mass_le_difference (N : ℕ) (hN : 3 ≤ N) :
    let I := Ioo (N^2) ((N+1)^2)
    let C := I.filter (fun k => k.Coprime 30)
    let P (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1<a.2)
    let w (a : ℕ × ℕ) := (Real.log a.2-Real.log a.1)/2
    (∑ k ∈ I, Λ k)-930 ≤
      (∑ k ∈ C, ∑ a ∈ P k, (liouville a.1:ℝ)*w a)-
      (∑ k ∈ C, ∑ a ∈ P k, (liouville a.2:ℝ)*w a) := by
  classical
  dsimp only
  let I := Ioo (N^2) ((N+1)^2)
  let C := I.filter (fun k => k.Coprime 30)
  let P (k : ℕ) := k.divisorsAntidiagonal.filter (fun a => a.1<a.2)
  let w (a : ℕ × ℕ) := (Real.log a.2-Real.log a.1)/2
  have each (k) (hk : k ∈ C) : Λ k ≤ ∑ a ∈ P k, ((liouville a.1:ℝ)-liouville a.2)*w a := by
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hk).1
    have ns : ¬IsSquare k := by
      rintro ⟨t,rfl⟩
      rcases le_or_gt t N with ht|ht
      · exact (not_le_of_gt hl) (by simpa [pow_two] using Nat.mul_le_mul ht ht)
      · exact (not_le_of_gt hu) (by simpa [pow_two] using Nat.mul_le_mul ht ht)
    rw [show (∑ a ∈ P k, ((liouville a.1:ℝ)-liouville a.2)*w a) = _ from
      OMA.R_oeis_a053001_R2.nonsquare_weight ns]
    have one : (1,k) ∈ k.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,by omega⟩
    have z := single_le_sum (s:=k.divisorsAntidiagonal)
      (f:=fun a : ℕ × ℕ => if IsSquare a.1 then Λ a.2 else 0)
      (fun a _ => by split <;> simp [vonMangoldt_nonneg]) one
    simpa using z
  have kept := sum_le_sum each
  simp only [sub_mul,sum_sub_distrib] at kept
  have miss := omitted_mass N hN
  have total := sum_filter_add_sum_filter_not I (fun k => k.Coprime 30) (fun k => Λ k)
  change (∑ k ∈ C, Λ k)+_=_ at total
  change (∑ k ∈ I, Λ k)-930 ≤ _
  linarith only [total,miss,kept]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem four_shifts_suffice (correlations : ∀ s : ℕ, 2240 ≤ s →
    let K := s+1
    let u := (19*K+3)/4
    let v := (43*K+5)/6
    let w := (42*K+4)/5
    let test (lo hi : ℕ) : Prop :=
      let i := 20*K-lo
      let t := 2^(10*s-hi-s/20)
      let values (b : ℕ) := (((range t).sort (· ≤ ·)).map (fun j => b+j+1)).map moebius
      64*(∑ b ∈ range (2^i), (((values b).sublistsLen 4).map List.prod).sum) ≤
        ((2^(40+i/100)*2^i*t^2:ℕ):ℤ)
    test 0 u ∧ test u v ∧ test v w ∧ test w (9*K)) : H4 := by
  let cut1 (s : ℕ) := (19*(s+1)+3)/4

  let cut2 (s : ℕ) := (43*(s+1)+5)/6

  let cut3 (s : ℕ) := (42*(s+1)+4)/5

  let exponent (s j : ℕ) := 10*s-j-s/20

  let T (s j : ℕ) := 2^(exponent s j)

  let admissible (s i j : ℕ) : Prop :=
    11*(s+1) ≤ i ∧ i ≤ 20*(s+1) ∧
    17+(s/128-5)+j+exponent s j ≤ 10*s ∧
    10+17*3+40+i/100+i+(s/128-5)*7 ≤ 10*s+2*exponent s j

  have bands {s : ℕ} (hs : 2240 ≤ s) :
      let E := 20*(s+1)
      admissible s E (cut1 s) ∧ admissible s (E-cut1 s) (cut2 s) ∧
      admissible s (E-cut2 s) (cut3 s) ∧ admissible s (E-cut3 s) (9*(s+1)) := by
    dsimp [admissible,cut1,cut2,cut3,exponent]
    refine ⟨?_,?_,?_,?_⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

  have scale {s i j : ℕ} (hs : 2240 ≤ s) (h : admissible s i j) :
      1024*(s+1)*(256*i^2)^3*(2^(40+i/100)*2^i) ≤ 2^(10*s)*(T s j)^2 := by
    have hk := K_bound hs
    have comp := Nat.pow_le_pow_left h.2.1 2
    have c : 256*i^2 ≤ 2^17*(s+1)^2 := by nlinarith only [comp,Nat.zero_le ((s+1)^2)]
    calc
      _ ≤ 1024*(s+1)*(2^17*(s+1)^2)^3*(2^(40+i/100)*2^i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 3))
      _ = 2^(10+17*3+40+i/100+i)*(s+1)^7 := by
        simp only [pow_add,Nat.mul_pow]
        ring
      _ ≤ 2^(10+17*3+40+i/100+i)*(2^(s/128-5))^7 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 7)
      _ = 2^(10+17*3+40+i/100+i+(s/128-5)*7) := by rw [← pow_mul,← pow_add]
      _ ≤ 2^(10*s+2*exponent s j) := Nat.pow_le_pow_right (by decide) h.2.2.2
      _ = _ := by dsimp [T]; rw [← pow_mul,← pow_add,Nat.mul_comm 2 (exponent s j)]

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  let es (k : ℕ) (l : List ℤ) : ℤ := ((l.sublistsLen k).map List.prod).sum

  let sqMass (l : List ℤ) : ℤ := (l.map (fun a => a^2)).sum

  have es_cons (k : ℕ) (a : ℤ) (l : List ℤ) :
      es (k+1) (a::l) = es (k+1) l + a*es k l := by
    have mult (t : List (List ℤ)) :
        (t.map (fun r => a*r.prod)).sum = a*(t.map List.prod).sum := by
      induction t with
      | nil => simp
      | cons r rs ih => simp [ih,mul_add]
    simp only [es,List.sublistsLen_succ_cons,List.map_append,List.sum_append,List.map_map]
    exact congrArg (_+·) (mult _)

  have first_es (l : List ℤ) : es 1 l=l.sum := by
    simp [es,List.sublistsLen_one,List.map_map,Function.comp_def]

  have identities (l : List ℤ) (ternary : ∀ a ∈ l, a=-1 ∨ a=0 ∨ a=1) :
      2*es 2 l = l.sum^2-sqMass l ∧
      6*es 3 l = l.sum^3-3*l.sum*sqMass l+2*l.sum ∧
      24*es 4 l = l.sum^4-6*l.sum^2*sqMass l+3*(sqMass l)^2+8*l.sum^2-6*sqMass l := by
    induction l with
    | nil => norm_num [es,sqMass]
    | cons a l ih =>
      obtain ⟨h2,h3,h4⟩ := ih (fun b hb => ternary b (List.mem_cons_of_mem a hb))
      have hq : sqMass (a::l)=a^2+sqMass l := rfl
      rw [es_cons 1,es_cons 2,es_cons 3,first_es,hq,List.sum_cons]
      rcases ternary a (List.mem_cons_self ..) with rfl|rfl|rfl <;>
        refine ⟨?_,?_,?_⟩ <;> norm_num1 <;> linarith only [h2,h3,h4]

  have distinct_fourth (l : List ℤ) (ternary : ∀ a ∈ l, a=-1 ∨ a=0 ∨ a=1) :
      l.sum^4 ≤ 48*es 4 l+30*(sqMass l)^2+12*sqMass l := by
    have h := (identities l ternary).2.2
    nlinarith only [h,sq_nonneg (l.sum^2-6*sqMass l),sq_nonneg l.sum]

  have mobius_fourth (indices : List ℕ) :
      let l := indices.map (fun i => moebius i)
      l.sum^4 ≤ 48*es 4 l+30*(sqMass l)^2+12*sqMass l := by
    apply distinct_fourth
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rcases moebius_eq_or i with h|h|h <;> simp [h]

  have sqmass_card (ids : List ℕ) :
      sqMass (ids.map moebius) ≤ (ids.length:ℤ) := by
    induction ids with
    | nil => simp [sqMass]
    | cons i l ih =>
      change moebius i^2+sqMass (l.map moebius) ≤ ↑(l.length+1)
      push_cast
      rcases moebius_eq_or i with h|h|h <;> rw [h] <;> linarith only [ih]

  have sqmass_nonneg (l : List ℤ) : 0 ≤ sqMass l := by
    induction l with
    | nil => simp [sqMass]
    | cons a l ih => exact add_nonneg (sq_nonneg a) ih

  let bandExcess (s i T : ℕ) (τ : ℝ) : ℝ :=
    ∑ b ∈ Ico (2^(11*s)) (2^i), max (-(mobiusWindow T b:ℝ)-τ) 0

  let fourthThreshold (i t : ℕ) : ℝ := (t:ℝ)/(256*(i:ℝ)^2)

  let fourthMoment (i t : ℕ) : ℝ :=
    ∑ b ∈ range (2^i), (max (-(mobiusWindow t b:ℝ)-fourthThreshold i t) 0)^4

  let fourthBound (i t : ℕ) : Prop :=
    fourthMoment i t ≤ ((2^(40+i/100)*2^i:ℕ):ℝ)*(t:ℝ)^2

  let tailBound (s i t : ℕ) : Prop :=
    1024*((s+1:ℕ):ℝ)*bandExcess s i t (2*fourthThreshold i t) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)

  have moment_tail {s i j : ℕ} (hs : 2240 ≤ s) (band : admissible s i j)
      (moment : fourthBound i (T s j)) : tailBound s i (T s j) := by
    have il := band.1
    let K := s+1
    let a := fourthThreshold i (T s j)
    let D := bandExcess s i (T s j) (2*a)
    let c := 256*(i:ℝ)^2
    let U := Ico (2^(11*s)) (2^i)
    let u := fun b => -(mobiusWindow (T s j) b:ℝ)
    have iPos : 0 < i := by omega
    have hc : 0 < c := by dsimp [c]; positivity
    have ht : 0 < (T s j:ℝ) := by dsimp [T]; positivity
    have hk : 0 ≤ (K:ℝ) := by positivity
    have apos : 0 ≤ a := (div_pos ht hc).le
    have partialBound : (∑ b ∈ U, (max (u b-a) 0)^4) ≤ fourthMoment i (T s j) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        exact mem_range.mpr (mem_Ico.mp hb).2
      · intro b _ _
        positivity
    have smoothing : D*(T s j:ℝ)^3 ≤ c^3*fourthMoment i (T s j) :=
      (clipped_moment U u ht hc).trans
        (mul_le_mul_of_nonneg_left partialBound (pow_nonneg hc.le 3))
    have scale : 1024*(K:ℝ)*c^3*((2^(40+i/100)*2^i:ℕ):ℝ) ≤
        ((2^(10*s):ℕ):ℝ)*(T s j:ℝ)^2 := by
      dsimp [c]
      exact_mod_cast scale hs band
    exact transfer hk ht hc.le smoothing moment scale

  let fourBounds (s : ℕ) : Prop :=
    let E := 20*(s+1)
    fourthBound E (T s (cut1 s)) ∧ fourthBound (E-cut1 s) (T s (cut2 s)) ∧
      fourthBound (E-cut2 s) (T s (cut3 s)) ∧ fourthBound (E-cut3 s) (T s (9*(s+1)))

  let allTails (s : ℕ) : Prop :=
    let E := 20*(s+1)
    tailBound s E (T s (cut1 s)) ∧ tailBound s (E-cut1 s) (T s (cut2 s)) ∧
      tailBound s (E-cut2 s) (T s (cut3 s)) ∧ tailBound s (E-cut3 s) (T s (9*(s+1)))

  let shifts (b t : ℕ) := ((range t).sort (· ≤ ·)).map (fun j => b+j+1)

  let fourCorrelation (i t : ℕ) : ℤ :=
    ∑ b ∈ range (2^i), es 4 ((shifts b t).map moebius)

  let correlationBound (i t : ℕ) : Prop :=
    64*fourCorrelation i t ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ)

  have window_le_corr (b t : ℕ) (ht : 1 ≤ t) :
      (mobiusWindow t b)^4 ≤ 48*es 4 ((shifts b t).map moebius)+42*(t:ℤ)^2 := by
    let l := (shifts b t).map moebius
    have eq : mobiusWindow t b = l.sum := by
      have h := List.sum_toFinset (fun j => moebius (b+j+1)) ((range t).sort_nodup (· ≤ ·))
      have r : (List.range t).toFinset = range t := by ext k; simp
      simpa [r,l,shifts,mobiusWindow,window,List.map_map,Function.comp_def] using h
    have m := mobius_fourth (shifts b t)
    change l.sum^4 ≤ 48*es 4 l+30*(sqMass l)^2+12*sqMass l at m
    have lb := sqmass_nonneg l
    have ub : sqMass l ≤ t := by simpa [l,shifts] using sqmass_card (shifts b t)
    have sq := pow_le_pow_left₀ lb ub 2
    have ti : 1 ≤ (t:ℤ) := by exact_mod_cast ht
    have t2 : (t:ℤ) ≤ (t:ℤ)^2 := by nlinarith only [mul_nonneg (show 0 ≤ (t:ℤ)-1 by omega) (show 0 ≤ (t:ℤ) by omega)]
    rw [eq]
    nlinarith only [m,sq,ub,t2]

  have fourth_of_correlation (i t : ℕ) (ht : 1 ≤ t) (corr : correlationBound i t) :
      fourthBound i t := by
    classical
    have base := sum_le_sum (s := range (2^i)) (fun b _ => window_le_corr b t ht)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at base
    change (∑ b ∈ range (2^i), (mobiusWindow t b)^4) ≤
      48*fourCorrelation i t+42*(((2^i:ℕ):ℤ)*(t:ℤ)^2) at base
    have big : (168:ℕ) ≤ 2^(40+i/100) :=
      (by decide : 168 ≤ 2^40).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have diag : 168*(2^i:ℕ)*t^2 ≤ 2^(40+i/100)*2^i*t^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big)
    have diag' : (168:ℤ)*((2^i:ℕ):ℤ)*(t:ℤ)^2 ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ) := by exact_mod_cast diag
    change 64*fourCorrelation i t ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ) at corr
    have full : (∑ b ∈ range (2^i), (mobiusWindow t b)^4) ≤ ((2^(40+i/100)*2^i*t^2:ℕ):ℤ) := by
      linarith only [base,diag',corr]
    have fullR : (∑ b ∈ range (2^i), (mobiusWindow t b:ℝ)^4) ≤
        ((2^(40+i/100)*2^i:ℕ):ℝ)*(t:ℝ)^2 := by exact_mod_cast full
    apply le_trans _ fullR
    apply sum_le_sum
    intro b _
    have hz : 0 ≤ fourthThreshold i t := by dsimp only [fourthThreshold]; positivity
    have le : max (-(mobiusWindow t b:ℝ)-fourthThreshold i t) 0 ≤ |(mobiusWindow t b:ℝ)| := by
      apply max_le _ (abs_nonneg _)
      linarith only [neg_le_abs (mobiusWindow t b:ℝ),hz]
    simpa only [(by decide : Even 4).pow_abs] using pow_le_pow_left₀ (le_max_right ..) le 4

  let fourCorrelationBounds (s : ℕ) : Prop :=
    let E := 20*(s+1)
    correlationBound E (T s (cut1 s)) ∧ correlationBound (E-cut1 s) (T s (cut2 s)) ∧
      correlationBound (E-cut2 s) (T s (cut3 s)) ∧ correlationBound (E-cut3 s) (T s (9*(s+1)))

  have four_moments_of_correlations {s : ℕ} (h : fourCorrelationBounds s) : fourBounds s := by
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) a, fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) b,
      fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) c, fourth_of_correlation _ _ (Nat.one_le_pow _ _ (by decide)) d⟩

  intro s hs
  obtain ⟨ba,bb,bc,bd⟩ := bands hs
  have m : fourCorrelationBounds s := correlations s hs
  obtain ⟨ma,mb,mc,md⟩ := four_moments_of_correlations m
  show allTails s
  exact ⟨moment_tail hs ba ma,moment_tail hs bb mb,moment_tail hs bc mc,moment_tail hs bd md⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a053001_R2.H4 := by
  let cut1 (s : ℕ) := (19*(s+1)+3)/4

  let cut2 (s : ℕ) := (43*(s+1)+5)/6

  let cut3 (s : ℕ) := (42*(s+1)+4)/5

  let exponent (s j : ℕ) := 10*s-j-s/20

  let T (s j : ℕ) := 2^(exponent s j)

  let admissible (s i j : ℕ) : Prop :=
    11*(s+1) ≤ i ∧ i ≤ 20*(s+1) ∧
    17+(s/128-5)+j+exponent s j ≤ 10*s ∧
    10+17*3+40+i/100+i+(s/128-5)*7 ≤ 10*s+2*exponent s j

  have bands {s : ℕ} (hs : 2240 ≤ s) :
      let E := 20*(s+1)
      admissible s E (cut1 s) ∧ admissible s (E-cut1 s) (cut2 s) ∧
      admissible s (E-cut2 s) (cut3 s) ∧ admissible s (E-cut3 s) (9*(s+1)) := by
    dsimp [admissible,cut1,cut2,cut3,exponent]
    refine ⟨?_,?_,?_,?_⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

  have edge {s i j : ℕ} (hs : 2240 ≤ s) (h : admissible s i j) :
      100000*(s+1)*2^j*T s j ≤ 2^(10*s) := by
    have hk := K_bound hs
    calc
      _ ≤ 2^17*2^(s/128-5)*2^j*2^(exponent s j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hk))
      _ = 2^(17+(s/128-5)+j+exponent s j) := by rw [← pow_add,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h.2.2.1

  let leftEnd (n m : ℕ) := max ((n-1)^2/m) (Nat.nthRoot 10 (n^11))

  let rightEnd (n m : ℕ) := (n^2-1)/m

  let middleValue (n m : ℕ) : ℤ := ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), moebius d

  let window (f : ℕ → ℤ) (T b : ℕ) := ∑ j ∈ range T, f (b+j)

  have smooth (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (l r T : ℕ) :
      |(∑ b ∈ Ico l r, window f T b) - (T:ℤ)*window f (r-l) l| ≤ 2*(T:ℤ)^2 := by
    rw [sum_Ico_eq_sum_range]
    dsimp only [window]
    rw [sum_comm]
    exact weighted_shifts f hf l (r-l) T

  have signed_family (I : Finset ℕ) (l r : ℕ → ℕ)
      (disj : (↑I : Set ℕ).PairwiseDisjoint (fun q => Ico (l q) (r q)))
      (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1) (T : ℕ) :
      (T:ℤ)*(∑ q ∈ I, -window f (r q-l q) (l q)) ≤
        2*(I.card:ℤ)*(T:ℤ)^2 +
          ∑ b ∈ I.biUnion (fun q => Ico (l q) (r q)), -window f T b := by
    rw [sum_biUnion disj, mul_sum]
    have each (q : ℕ) : (T:ℤ)*(-window f (r q-l q) (l q)) ≤
        2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b := by
      rw [sum_neg_distrib, mul_neg]
      have s := (le_abs_self _).trans (smooth f hf (l q) (r q) T)
      linarith
    have all := sum_le_sum (s := I) (fun q _ => each q)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using
      (show (∑ q ∈ I, (T:ℤ)*(-window f (r q-l q) (l q))) ≤
        ∑ q ∈ I, (2*(T:ℤ)^2 + ∑ b ∈ Ico (l q) (r q), -window f T b) from all) |>.trans_eq (by
          simp [sum_add_distrib]; ring)

  let mobiusWindow (T b : ℕ) : ℤ := window (fun n => moebius (n+1)) T b

  have as_window (n m : ℕ) : middleValue n m =
      mobiusWindow (rightEnd n m-leftEnd n m) (leftEnd n m) := by
    let l := leftEnd n m
    let r := rightEnd n m
    change (∑ d ∈ Ioc l r, moebius d) = ∑ j ∈ range (r-l), moebius (l+j+1)
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply sum_congr rfl
    intro i _
    congr 1
    omega

  let cofactors (n : ℕ) := (Icc 1 n).filter (fun m => m^10 ≤ n^9)

  have whole_large_sum (n : ℕ) (hn : 1≤n) :
      (∑ k ∈ Ioo ((n-1)^2) (n^2),
        ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => n^11 < p.1^10), (moebius p.1 : ℝ)*Real.log p.2) =
      ∑ m ∈ cofactors n, (middleValue n m:ℝ)*Real.log m := by
    classical
    let pairs (k : ℕ) := k.divisorsAntidiagonal.filter (fun p => n^11<p.1^10)
    let w (p : ℕ × ℕ) : ℝ := (moebius p.1 : ℝ)*Real.log p.2
    change (∑ k ∈ Ioo ((n-1)^2) (n^2), ∑ p ∈ pairs k, w p) = _
    dsimp only [middleValue]
    push_cast
    simp_rw [sum_mul]
    change _ = ∑ m ∈ cofactors n, ∑ d ∈ Ioc (leftEnd n m) (rightEnd n m), w (d,m)
    rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun a _ => ⟨a.2.2,a.2.1⟩) (fun b _ => ⟨b.2*b.1,(b.2,b.1)⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k,d,m⟩ h
      simp only [mem_sigma,mem_Ioo,pairs,mem_filter,Nat.mem_divisorsAntidiagonal] at h
      obtain ⟨⟨lo,hi⟩,⟨eq,kn⟩,big⟩ := h
      subst k
      have mp : 0 < m := by by_contra! hz; simp [show m=0 by omega] at kn
      have mb : m^10 ≤ n^9 := by
        have pos : 0<n^11 := by positivity
        apply (Nat.le_of_mul_le_mul_left _ pos)
        calc
          n^11*m^10 ≤ d^10*m^10 := Nat.mul_le_mul_right _ big.le
          _ = (d*m)^10 := (Nat.mul_pow ..).symm
          _ ≤ (n^2)^10 := Nat.pow_le_pow_left hi.le 10
          _ = n^11*n^9 := by ring
      have mn : m ≤ n := by
        by_contra! no
        have a := Nat.pow_lt_pow_left no (by decide : 10≠0)
        have b : n^9 ≤ n^10 := Nat.pow_le_pow_right hn (by decide)
        omega
      simp only [mem_sigma,cofactors,mem_filter,mem_Icc,mem_Ioc,leftEnd,max_lt_iff,rightEnd]
      exact ⟨⟨⟨mp,mn⟩,mb⟩,⟨(Nat.div_lt_iff_lt_mul mp).mpr lo,
        (Nat.nthRoot_lt_iff (by decide)).mpr big⟩,(Nat.le_div_iff_mul_le mp).mpr (by omega)⟩
    · rintro ⟨m,d⟩ h
      simp only [mem_sigma,cofactors,mem_filter,mem_Icc,mem_Ioc,leftEnd,max_lt_iff,rightEnd] at h
      obtain ⟨⟨⟨mp,_⟩,_⟩,⟨l,big⟩,r⟩ := h
      have lo := (Nat.div_lt_iff_lt_mul mp).mp l
      have high := (Nat.le_div_iff_mul_le mp).mp r
      have np : 0<n^2 := by positivity
      simp only [mem_sigma,mem_Ioo,pairs,mem_filter,Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨lo,by omega⟩,⟨trivial,by omega⟩,(Nat.nthRoot_lt_iff (by decide)).mp big⟩
    · rintro ⟨k,d,m⟩ h
      simp only [mem_sigma,pairs,mem_filter,Nat.mem_divisorsAntidiagonal] at h
      obtain ⟨_,⟨eq,_⟩,_⟩ := h
      subst k
      rfl
    · intros; rfl
    · intros; rfl

  have m_bounds {n s m : ℕ} (hn : 0 < n) (upper : n < 2^(10*(s+1)))
      (hm : m ∈ cofactors n) :
      m ≤ 2^(9*(s+1)) ∧ rightEnd n m ≤ 2^(20*(s+1)) := by
    obtain ⟨⟨mp,mn⟩,small⟩ := (show (1 ≤ m ∧ m ≤ n) ∧ m^10 ≤ n^9 by
      simpa [cofactors] using hm)
    constructor
    · apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
      apply small.trans
      apply (Nat.pow_le_pow_left upper.le 9).trans_eq
      simp only [← pow_mul]
      congr 1
      omega
    · calc
        rightEnd n m ≤ n^2 := (Nat.div_le_self ..).trans (Nat.sub_le ..)
        _ ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left upper.le 2
        _ = _ := by rw [← pow_mul]; congr 1; omega

  have separated {n s : ℕ} (large : 96 ≤ s) (low : 2^(10*s) ≤ n)
      (upper : n < 2^(10*(s+1))) {u v : ℕ} (hu : u ∈ cofactors n) (uv : u < v) :
      rightEnd n v ≤ leftEnd n u := by
    have n4 : 4 ≤ n := (show 2^2 ≤ 2^(10*s) from Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have up := (m_bounds (by omega) upper hu).1
    have order : 4*u ≤ n := by
      calc
        _ ≤ 2^2*2^(9*(s+1)) := Nat.mul_le_mul_left 4 up
        _ = 2^(2+9*(s+1)) := (pow_add ..).symm
        _ ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
    have un := (mem_Icc.mp (mem_filter.mp hu).1).1
    have e : n-1+1=n := by omega
    have sq := congrArg (fun a : ℕ => a^2) e
    have x := Nat.mul_le_mul_right n order
    have width : (2*n)*u ≤ (n-1)^2 := by nlinarith only [x,sq,n4,e,sq_nonneg (n-1:ℤ)]
    dsimp only [rightEnd, leftEnd]
    apply le_trans _ (le_max_left _ _)
    apply (Nat.div_le_div_right _).trans (right_le_left un uv width)
    nlinarith only [sq,e, Nat.sub_le (n^2) 1]

  have length_sum {I : Finset ℕ} {n s : ℕ} (hn : 1 ≤ n)
      (upper : n < 2^(10*(s+1))) (sub : I ⊆ cofactors n) :
      ((∑ m ∈ I, (rightEnd n m-leftEnd n m):ℕ):ℝ) ≤ 40*(n:ℝ)*(s+1) := by
    have small : I ⊆ Icc 1 n := fun m hm => (mem_filter.mp (sub hm)).1
    have hlog : Real.log n ≤ 10*((s:ℝ)+1) := by
      have rpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log rpos (show (n:ℝ) ≤ 2^(10*(s+1)) by exact_mod_cast upper.le)
      rw [Real.log_pow] at h
      push_cast at h
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 10*((s:ℝ)+1) by positivity)
      linarith
    have harm := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    have each (m) (hm : m ∈ I) :
        ((rightEnd n m-leftEnd n m:ℕ):ℝ) ≤ 3*(n:ℝ)*(m:ℝ)⁻¹ := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (small hm)
      have count := length_budget n m hn mp mn
      rw [Nat.card_Ioc] at count
      have bounds : rightEnd n m-leftEnd n m ≤ n^2/m-(n-1)^2/m :=
        tsub_le_tsub (Nat.div_le_div_right (Nat.sub_le ..)) (le_max_left ..)
      have hx := (Nat.mul_le_mul_left m bounds).trans count
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast mp)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    push_cast
    calc
      _ ≤ ∑ m ∈ I, 3*(n:ℝ)*(m:ℝ)⁻¹ := sum_le_sum each
      _ ≤ ∑ m ∈ Icc 1 n, 3*(n:ℝ)*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg small (by intros; positivity)
      _ = 3*(n:ℝ)*∑ m ∈ Icc 1 n,(m:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ 3*(n:ℝ)*(1+Real.log n) := mul_le_mul_of_nonneg_left harm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*(n:ℝ) by positivity),
          Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) s)]

  let bandExcess (s i T : ℕ) (τ : ℝ) : ℝ :=
    ∑ b ∈ Ico (2^(11*s)) (2^i), max (-(mobiusWindow T b:ℝ)-τ) 0

  have group_raw (I : Finset ℕ) {s n i T : ℕ} (τ : ℝ) (hz : 0 ≤ τ)
      (hs : 96 ≤ s) (lo : 2^(10*s) ≤ n) (hi : n < 2^(10*(s+1)))
      (sub : I ⊆ cofactors n) (endBound : ∀ m ∈ I, rightEnd n m ≤ 2^i) :
      (T:ℝ)*((∑ m ∈ I, -middleValue n m:ℤ):ℝ) ≤
        2*(I.card:ℝ)*(T:ℝ)^2+40*(n:ℝ)*((s+1:ℕ):ℝ)*τ+bandExcess s i T τ := by
    classical
    let K := s+1
    let U := I.biUnion (fun m => Ico (leftEnd n m) (rightEnd n m))
    let W := fun b => (mobiusWindow T b:ℝ)
    let D := bandExcess s i T τ
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have disj : (↑I : Set ℕ).PairwiseDisjoint (fun m => Ico (leftEnd n m) (rightEnd n m)) := by
      intro u hu v hv ne
      apply disjoint_left.mpr
      intro b bu bv
      have l := mem_Ico.mp bu
      have r := mem_Ico.mp bv
      rcases lt_or_gt_of_ne ne with h|h
      · have := separated hs lo hi (sub hu) h
        omega
      · have := separated hs lo hi (sub hv) h
        omega
    have low : 2^(11*s) ≤ Nat.nthRoot 10 (n^11) := by
      apply (Nat.le_nthRoot_iff (by decide : 10≠0)).mpr
      calc
        _ = (2^(10*s))^11 := by simp only [← pow_mul]; congr 1; omega
        _ ≤ n^11 := Nat.pow_le_pow_left lo 11
    have inc : U ⊆ Ico (2^(11*s)) (2^i) := by
      intro b hb
      obtain ⟨m,hm,hb⟩ := mem_biUnion.mp hb
      obtain ⟨l,r⟩ := mem_Ico.mp hb
      exact mem_Ico.mpr ⟨low.trans ((le_max_right ..).trans l),r.trans_le (endBound m hm)⟩
    have card : (U.card:ℝ) ≤ 40*(n:ℝ)*K := by
      dsimp [U]
      rw [card_biUnion disj]
      simp_rw [Nat.card_Ico]
      simpa [K] using length_sum hn hi sub
    have signed := signed_family I (leftEnd n) (rightEnd n) disj
      _ abs_mobius T
    change (T:ℤ)*(∑ m ∈ I, -mobiusWindow
      (rightEnd n m-leftEnd n m) (leftEnd n m)) ≤
      2*(I.card:ℤ)*(T:ℤ)^2+∑ b ∈ U, -mobiusWindow T b at signed
    simp_rw [← as_window] at signed
    have sig : (T:ℝ)*((∑ m ∈ I, -middleValue n m:ℤ):ℝ) ≤
      2*(I.card:ℝ)*(T:ℝ)^2+∑ b ∈ U, -W b := by dsimp [W]; exact_mod_cast signed
    have each (b : ℕ) : -W b ≤ τ+max (-W b-τ) 0 := by linarith [le_max_left (-W b-τ) 0]
    have upper := sum_le_sum (s := U) (fun b _ => each b)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at upper
    have extend : (∑ b ∈ U, max (-W b-τ) 0) ≤ D :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => le_max_right ..)
    have c := mul_le_mul_of_nonneg_right card hz
    change _ ≤ 2*(I.card:ℝ)*(T:ℝ)^2+40*(n:ℝ)*(K:ℝ)*τ+D
    linarith only [sig,upper,extend,c]

  have end_from_cofactor {s n m j : ℕ} (hi : n < 2^(10*(s+1)))
      (hj : j ≤ 20*(s+1)) (hm : 2^j ≤ m) : rightEnd n m ≤ 2^(20*(s+1)-j) := by
    have hm' : 0 < m := (show 0 < 2^j by positivity).trans_le hm
    have sq : n^2 ≤ 2^(20*(s+1)) := calc
      n^2 ≤ (2^(10*(s+1)))^2 := Nat.pow_le_pow_left hi.le 2
      _ = _ := by rw [← pow_mul]; congr 1; omega
    have l : rightEnd n m*2^j ≤ n^2 := (Nat.mul_le_mul_left _ hm).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le ..))
    have total := l.trans sq
    have eq : 2^(20*(s+1)-j)*2^j = 2^(20*(s+1)) := by rw [← pow_add,Nat.sub_add_cancel hj]
    rw [← eq] at total
    exact Nat.le_of_mul_le_mul_right total (by positivity)

  have card_of_cofactor_cap {n A : ℕ} (I : Finset ℕ) (sub : I ⊆ cofactors n)
      (bounds : ∀ m ∈ I, m ≤ A) : I.card ≤ A := by
    have inc : I ⊆ Icc 1 A := fun m hm =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (sub hm)).1).1,bounds m hm⟩
    simpa [Nat.card_Icc] using card_le_card inc

  let fourthThreshold (i t : ℕ) : ℝ := (t:ℝ)/(256*(i:ℝ)^2)

  let tailBound (s i t : ℕ) : Prop :=
    1024*((s+1:ℕ):ℝ)*bandExcess s i t (2*fourthThreshold i t) ≤ ((2^(10*s):ℕ):ℝ)*(t:ℝ)

  have tail_group {s n i j : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1))) (band : admissible s i j)
      (I : Finset ℕ) (sub : I ⊆ cofactors n)
      (ends : ∀ m ∈ I, rightEnd n m ≤ 2^i)
      (card : I.card ≤ 2^j) (rawTail : tailBound s i (T s j)) :
      160*((s+1:ℕ):ℝ)*((∑ m ∈ I, -middleValue n m:ℤ):ℝ) ≤ n := by
    have il := band.1
    have edge := (Nat.mul_le_mul_right (T s j) (Nat.mul_le_mul_left (100000*(s+1)) card)).trans
      (edge hs band)
    let K := s+1
    let a := fourthThreshold i (T s j)
    let D := bandExcess s i (T s j) (2*a)
    let c := 256*(i:ℝ)^2
    have iPos : 0 < i := by omega
    have hc : 0 < c := by dsimp [c]; positivity
    have ht : 0 < (T s j:ℝ) := by dsimp [T]; positivity
    have hk : 0 ≤ (K:ℝ) := by positivity
    have apos : 0 ≤ a := (div_pos ht hc).le
    have rare : 1024*(K:ℝ)*D ≤ ((2^(10*s):ℕ):ℝ)*(T s j:ℝ) := rawTail
    have normal : 8192*(K:ℝ)^2*(2*a) ≤ T s j := by
      have il' : 11*(K:ℝ) ≤ i := by exact_mod_cast il
      have comp := pow_le_pow_left₀ (show 0 ≤ 11*(K:ℝ) by positivity) il' 2
      have cc : 16384*(K:ℝ)^2 ≤ c := by dsimp [c]; nlinarith only [comp,sq_nonneg (K:ℝ)]
      have id : c*a = T s j := by dsimp [c,a,fourthThreshold]; field_simp
      nlinarith only [mul_le_mul_of_nonneg_right cc apos,id]
    apply four_group_charge (T := (T s j:ℝ)) (Q := (I.card:ℝ)) (D := D) (τ := 2*a) hk ht
    · positivity
    · exact_mod_cast edge.trans lo
    · exact normal
    · exact rare.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lo) ht.le)
    · exact group_raw I (2*a) (by positivity) (by omega) lo hi sub ends

  let allTails (s : ℕ) : Prop :=
    let E := 20*(s+1)
    tailBound s E (T s (cut1 s)) ∧ tailBound s (E-cut1 s) (T s (cut2 s)) ∧
      tailBound s (E-cut2 s) (T s (cut3 s)) ∧ tailBound s (E-cut3 s) (T s (9*(s+1)))

  have weighted_of_strong_deficit (n s : ℕ) (hi : n < 2^(10*(s+1)))
      (charge : 40*((s+1:ℕ):ℝ)*((∑ m ∈ (cofactors n).filter (fun m => middleValue n m < 0),
        -middleValue n m:ℤ):ℝ) ≤ n) :
      -7*(n:ℝ)/40 ≤ ∑ m ∈ cofactors n, (middleValue n m:ℝ)*Real.log m := by
    let K := s+1
    let I := (cofactors n).filter (fun m => middleValue n m < 0)
    let d := ∑ m ∈ I, -middleValue n m
    change 40*(K:ℝ)*(d:ℝ) ≤ n at charge
    have logbound (m : ℕ) (hm : m ∈ cofactors n) : Real.log m ≤ 7*(K:ℝ) := by
      obtain ⟨mp,mn⟩ := mem_Icc.mp (mem_filter.mp hm).1
      have z : (m:ℝ) ≤ (2:ℝ)^(10*K) := by exact_mod_cast mn.trans hi.le
      have u := Real.log_le_log (show 0<(m:ℝ) by exact_mod_cast mp) z
      rw [Real.log_pow] at u
      push_cast at u
      have mult := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9]) (show 0 ≤ 10*(K:ℝ) by positivity)
      nlinarith only [u,mult]
    have each (m) (hm : m ∈ cofactors n) :
        -(middleValue n m:ℝ)*Real.log m ≤
          if middleValue n m < 0 then 7*(K:ℝ)*(-(middleValue n m:ℝ)) else 0 := by
      split_ifs with neg
      · have nm : (middleValue n m:ℝ) ≤ 0 := by exact_mod_cast neg.le
        simpa only [mul_comm (7*(K:ℝ))] using
          mul_le_mul_of_nonneg_left (logbound m hm) (neg_nonneg.mpr nm)
      · have nm : 0≤(middleValue n m:ℝ) := by exact_mod_cast le_of_not_gt neg
        have mpos := (mem_Icc.mp (mem_filter.mp hm).1).1
        have ml := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast mpos)
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nm) ml
    have all := sum_le_sum each
    simp only [neg_mul,sum_neg_distrib,← sum_filter,← mul_sum] at all
    have dc : (d:ℝ) = ∑ m ∈ I, -(middleValue n m:ℝ) := by simp [d]
    rw [dc] at charge
    dsimp [I] at charge
    rw [sum_neg_distrib] at charge
    linarith only [all,charge]

  have strong_large_sum {n s : ℕ} (hs : 2240 ≤ s)
      (lo : 2^(10*s) ≤ n) (hi : n < 2^(10*(s+1)))
      (moment : allTails s) : -7*(n:ℝ)/40 ≤ ∑ m ∈ cofactors n, (middleValue n m:ℝ)*Real.log m := by
    classical
    let K := s+1
    let I := (cofactors n).filter (fun m => middleValue n m < 0)
    let A := I.filter (fun m => m ≤ 2^(cut1 s))
    let J := I.filter (fun m => ¬m ≤ 2^(cut1 s))
    let B := J.filter (fun m => m ≤ 2^(cut2 s))
    let L := J.filter (fun m => ¬m ≤ 2^(cut2 s))
    let C := L.filter (fun m => m ≤ 2^(cut3 s))
    let D := L.filter (fun m => ¬m ≤ 2^(cut3 s))
    have si : I ⊆ cofactors n := filter_subset ..
    have sa : A ⊆ cofactors n := (filter_subset ..).trans si
    have sj : J ⊆ cofactors n := (filter_subset ..).trans si
    have sb : B ⊆ cofactors n := (filter_subset ..).trans sj
    have sl : L ⊆ cofactors n := (filter_subset ..).trans sj
    have sc : C ⊆ cofactors n := (filter_subset ..).trans sl
    have sd : D ⊆ cofactors n := (filter_subset ..).trans sl
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have ca : A.card ≤ 2^(cut1 s) := card_of_cofactor_cap A sa (fun m hm => (mem_filter.mp hm).2)
    have cb : B.card ≤ 2^(cut2 s) := card_of_cofactor_cap B sb (fun m hm => (mem_filter.mp hm).2)
    have cc : C.card ≤ 2^(cut3 s) := card_of_cofactor_cap C sc (fun m hm => (mem_filter.mp hm).2)
    have cd : D.card ≤ 2^(9*K) := card_of_cofactor_cap D sd (fun m hm => (m_bounds hn hi (sd hm)).1)
    obtain ⟨ga,gb,gc,gd⟩ := bands hs
    obtain ⟨ma,mb,mc,md⟩ := moment
    have pa := tail_group hs lo hi ga A sa (fun m hm => (m_bounds hn hi (sa hm)).2) ca ma
    have pb := tail_group hs lo hi gb B sb (fun m hm => end_from_cofactor hi
      (by dsimp [cut1]; omega) ((lt_of_not_ge ((mem_filter.mp (mem_filter.mp hm).1).2)).le)) cb mb
    have pc := tail_group hs lo hi gc C sc (fun m hm => end_from_cofactor hi
      (by dsimp [cut2]; omega) ((lt_of_not_ge ((mem_filter.mp (mem_filter.mp hm).1).2)).le)) cc mc
    have pd := tail_group hs lo hi gd D sd (fun m hm => end_from_cofactor hi
      (by dsimp [cut3]; omega) ((lt_of_not_ge ((mem_filter.mp hm).2)).le)) cd md
    let f := fun m => -middleValue n m
    have s1 : (∑ m ∈ A, f m)+(∑ m ∈ J, f m)=∑ m ∈ I, f m := sum_filter_add_sum_filter_not I _ f
    have s2 : (∑ m ∈ B, f m)+(∑ m ∈ L, f m)=∑ m ∈ J, f m := sum_filter_add_sum_filter_not J _ f
    have s3 : (∑ m ∈ C, f m)+(∑ m ∈ D, f m)=∑ m ∈ L, f m := sum_filter_add_sum_filter_not L _ f
    have eq : ((∑ m ∈ I, f m:ℤ):ℝ) =
        ((∑ m ∈ A, f m:ℤ):ℝ)+((∑ m ∈ B, f m:ℤ):ℝ)+
        ((∑ m ∈ C, f m:ℤ):ℝ)+((∑ m ∈ D, f m:ℤ):ℝ) := by
      exact_mod_cast (by omega : (∑ m ∈ I, f m)=(∑ m ∈ A, f m)+(∑ m ∈ B, f m)+
        (∑ m ∈ C, f m)+(∑ m ∈ D, f m))
    have charge : 40*(K:ℝ)*((∑ m ∈ I, f m:ℤ):ℝ) ≤ n := by
      rw [eq]
      dsimp only [f]
      nlinarith only [pa,pb,pc,pd]
    exact weighted_of_strong_deficit n s hi charge

  have mass_of_tails {n s : ℕ} (hs : 2240 ≤ s) (lo : 2^(10*s) ≤ n)
      (hi : n < 2^(10*(s+1)))
      (small : 11*(n:ℝ)/6 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2),
        ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11),
          (moebius p.1:ℝ)*Real.log p.2) (moment : allTails s) :
      199*(n:ℝ)/120 ≤ ∑ k ∈ Ioo ((n-1)^2) (n^2), Λ k := by
    have hn : 1 ≤ n := (show 0 < 2^(10*s) by positivity).trans_le lo
    have large := strong_large_sum hs lo hi moment
    rw [← whole_large_sum n (by omega)] at large
    have joined := add_le_add small large
    rw [← sum_add_distrib] at joined
    have eq (k : ℕ) :
        (∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1^10 ≤ n^11), (moebius p.1:ℝ)*Real.log p.2) +
         (∑ p ∈ k.divisorsAntidiagonal.filter (fun p => n^11 < p.1^10), (moebius p.1:ℝ)*Real.log p.2) = Λ k := by
      rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
      have spl := sum_filter_add_sum_filter_not k.divisorsAntidiagonal
        (fun p => p.1^10 ≤ n^11) (fun p : ℕ × ℕ => (moebius p.1:ℝ)*Real.log p.2)
      simp only [not_le] at spl
      exact spl
    simp_rw [eq] at joined
    linarith only [joined]

  intro finite baseline small moment N hN
  by_cases h : N+1 < 2^22400
  · exact upper_finite N hN (finite N hN h)
  let n := N+1
  have big : 2^22400 ≤ n := le_of_not_gt h
  obtain ⟨hs,lo,hi⟩ := explicit_scale n big
  have tails : allTails (n.log2/10) := moment _ hs
  have mass := mass_of_tails hs lo hi (small n big) tails
  have detect := mass_le_difference N (by omega)
  have upper := baseline N big
  dsimp only at detect
  dsimp only [n,Nat.add_sub_cancel] at mass
  push_cast at mass
  have size : (1000000:ℝ) ≤ N := by exact_mod_cast (show 1000000 ≤ N by omega)
  linarith only [mass,detect,upper,size]

end OMA.R_oeis_a053001_R2_H4_R1
