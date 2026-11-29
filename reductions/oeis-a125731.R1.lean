import OMAStatements.S_oeis_a125731

/-!
For a prospective target n, run the allowed moves backwards by replacing it
with (w*n-1)/3, where w is the least of 1,2,4,8 that keeps the predecessor
integral and prime to 3. Starting on a residue class modulo 243, the first
four replacements act on the whole arithmetic progression by affine maps.
In 156 of the 162 admissible classes one of those maps gives strict descent.
For the other six classes we verify descent up to one million. At arbitrary
scales a ternary sum bounds the proportion without descent. A separate
construction gives unbounded reachable integers in every admissible class.
-/
namespace OMA.R_oeis_a125731_R1

open OMA.S_oeis_a125731 Relation

private theorem halve_pow (e n : ℕ) : ReflTransGen Step (2 ^ e * n) n := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using (ReflTransGen.refl : ReflTransGen Step n n)
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    exact ih.head (Or.inr ⟨even_two_mul _, by omega⟩)

private theorem affine_step (s b u v e t : ℕ)
    (hs : 3 * u = 2 ^ e * s) (hb : 3 * v + 1 = 2 ^ e * b) :
    ReflTransGen Step (u*t+v) (s*t+b) := by
  have he : 3 * (u*t+v) + 1 = 2 ^ e * (s*t+b) := by
    linear_combination t * hs + hb
  exact (halve_pow e _).head (Or.inl he.symm)

/-- Every member of a certified progression has a positive smaller
predecessor not divisible by 3. No reachability conjecture is assumed. -/
theorem descent (n : ℕ) (hn : ¬ 3 ∣ n)
    (hex : n % 243 ∉ [1, 41, 122, 149, 176, 203]) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let scale (b : ℕ) := if b % 9 ∈ [4,7] then 1 else if b % 9 ∈ [2,8] then 2
    else if b % 9 = 1 then 4 else 8
  let advance (p : ℕ × ℕ) := (scale p.2 * p.1 / 3, (scale p.2 * p.2 - 1) / 3)
  let state (r j : ℕ) := advance^[j] (243, r)
  have table : ∀ r : Fin 243, ¬ 3 ∣ r.val → r.val ∉ [1,41,122,149,176,203] →
      (∀ j : Fin 4, ∃ e : Fin 4,
        3 * (state r (j.val+1)).1 = 2 ^ e.val * (state r j).1 ∧
        3 * (state r (j.val+1)).2 + 1 = 2 ^ e.val * (state r j).2) ∧
      ∃ j : Fin 5, (state r j).1 ≤ 243 ∧ 0 < (state r j).2 ∧
        (state r j).2 < r ∧ 3 ∣ (state r j).1 ∧ ¬ 3 ∣ (state r j).2 := by
    decide +kernel
  let r : Fin 243 := ⟨n % 243, Nat.mod_lt _ (by decide)⟩
  let t := n / 243
  have hn' : n = 243*t+r.val := by dsimp [t,r]; omega
  obtain ⟨steps, j, hs, hb, hlt, hdiv, hunit⟩ := table r (by omega) hex
  let val (k : ℕ) := (state r k).1 * t + (state r k).2
  have path (k : ℕ) (hk : k ≤ 4) : ReflTransGen Step (val k) n := by
    induction k with
    | zero => change ReflTransGen Step (243*t+r.val) n; rw [← hn']
    | succ k ih =>
      obtain ⟨e, he, he'⟩ := steps ⟨k, by omega⟩
      exact (affine_step _ _ _ _ e t he he').trans (ih (by omega))
  refine ⟨val j, ?_, ?_, ?_, path j (by omega)⟩
  · dsimp [val]; omega
  · unfold val
    have := Nat.mul_le_mul_right t hs
    omega
  · exact fun h => hunit ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdiv t)).mpr h)

/-- Split a sum into the three residue classes of its index. -/
private theorem sum_triples (f : ℕ → ℕ) (l : ℕ) :
    ∑ t ∈ Finset.range (3*l), f t =
      ∑ j ∈ Finset.range 3, ∑ t ∈ Finset.range l, f (3*t+j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ (n := l), Finset.sum_add_distrib]
    simp [Finset.sum_range_succ, Nat.add_assoc]

/-- A uniform upper bound on the number of targets with no descent in a block.
The targets are b, b+3, ..., b+3*(3^k-1), where b can be any positive
integer prime to 3. The relative upper bound is 2*(7/9)^k. -/
theorem count_without_descent (k b : ℕ) (hb : ¬ 3 ∣ b) :
    let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
    open Classical in
    3^k * ((Finset.range (3^k)).filter (fun t => bad (3*t+b))).card ≤
      (if b % 3 = 1 then 1 else 2) * 7^k := by
  let w (n : ℕ) : ℕ := if n % 9 ∈ [4,7] then 1 else if n % 9 ∈ [2,8] then 2
    else if n % 9 = 1 then 4 else 8
  let p (n : ℕ) := (w n * n - 1) / 3
  let v (n : ℕ) : ℕ := if n % 3 = 1 then 1 else 2
  have wperiod (n : ℕ) : w n = w (n%9) := by simp [w]
  have wpos (n : ℕ) : 0 < w n := by dsimp [w]; split_ifs <;> decide
  have localdata : ∀ r : Fin 9, ¬ 3 ∣ r.val →
      0 < p r ∧ ¬ 3 ∣ p r ∧ ¬ 3 ∣ w r ∧
      ∃ e : Fin 4, w r = 2^e.val ∧ 3*p r + 1 = w r * r := by decide +kernel
  have shift (s x t : ℕ) (hx : ¬ 3 ∣ x) :
      w (9*s*t+x) = w x ∧ p (9*s*t+x) = 3*(w x*s)*t + p x := by
    have hw : w (9*s*t+x) = w x := by simp [w, Nat.add_mod, Nat.mul_mod]
    refine ⟨hw, ?_⟩
    have hx' : 0 < w x * x := Nat.mul_pos (wpos x) (by omega)
    have he : w x * (9*s*t+x) = 9*(w x*s)*t + w x*x := by ring
    dsimp only [p]
    rw [hw, he]
    have hh : 9*(w x*s)*t = 3*(3*(w x*s)*t) := by ring
    rw [hh]; omega
  have data (n : ℕ) (hn : ¬ 3 ∣ n) :
      0 < p n ∧ ¬ 3 ∣ p n ∧ ¬ 3 ∣ w n ∧ ∃ e : Fin 4,
        w n = 2^e.val ∧ 3*p n + 1 = w n * n := by
    let r : Fin 9 := ⟨n%9, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hp, hu, hw, e, he, hstep⟩ := localdata r (by dsimp [r]; omega)
    have hn' : n = 9*1*(n/9)+r.val := by dsimp [r]; omega
    obtain ⟨h₁,h₂⟩ := shift 1 r (n/9) (by dsimp [r]; omega)
    rw [← hn'] at h₁ h₂
    rw [mul_assoc 3] at h₂
    refine ⟨by omega, by omega, h₁ ▸ hw, e, h₁.trans he, ?_⟩
    calc
      3*p n + 1 = 9*(n/9)*w r + (3*p r+1) := by rw [h₂]; ring
      _ = w n*n := by rw [hstep,h₁]; nth_rw 2 [hn']; ring
  have localmass : ∀ s : Fin 3, ∀ r : Fin 9, ¬ 3 ∣ s.val → ¬ 3 ∣ r.val →
      (∑ j ∈ Finset.range 3, w (3*s*j+r) * v (p (3*s*j+r))) = 7*v r := by
    decide +kernel
  have mass (s b : ℕ) (hs : ¬ 3 ∣ s) (hb : ¬ 3 ∣ b) :
      (∑ j ∈ Finset.range 3, w (3*s*j+b) * v (p (3*s*j+b))) = 7*v b := by
    have periodic (x : ℕ) (h : ¬ 3 ∣ x) :
        w x * v (p x) = w (x%9) * v (p (x%9)) := by
      have := (shift 1 (x%9) (x/9) (by omega)).2
      rw [show 9*1*(x/9)+x%9=x by omega] at this
      simp [this, v, wperiod x, Nat.add_mod, Nat.mul_mod]
    have term (j : ℕ) :
        w (3*s*j+b) * v (p (3*s*j+b)) =
          w (3*(s%3)*j+b%9) * v (p (3*(s%3)*j+b%9)) := by
      have h₁ : 3*s*j = 3*(s*j) := by ring
      have h₂ : 3*(s%3)*j = 3*((s%3)*j) := by ring
      rw [periodic _ (by rw [h₁]; omega), periodic (3*(s%3)*j+b%9) (by rw [h₂]; omega)]
      have he : (3*s*j+b)%9 = (3*(s%3)*j+b%9)%9 := by
        have h : 3*s*j+b = 9*((s/3)*j+b/9) + (3*(s%3)*j+b%9) := by
          have hs' := Nat.mod_add_div s 3
          have hb' := Nat.mod_add_div b 9
          linear_combination 3*j*(-hs') - hb'
        rw [h]; simp [Nat.add_mod, Nat.mul_mod]
      rw [he]
    rw [Finset.sum_congr rfl (fun j _ => term j)]
    have h := localmass ⟨s%3,by omega⟩ ⟨b%9,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    simpa [v, Nat.mod_mod_of_dvd b (by decide : 3 ∣ 9)] using h
  let cost : ℕ → ℕ → ℕ := Nat.rec v (fun _ prev n => w n * prev (p n))
  have moment (i s b : ℕ) (hs : ¬ 3 ∣ s) (hb : ¬ 3 ∣ b) :
      (∑ t ∈ Finset.range (3^i), cost i (3*s*t+b)) = 7^i * v b := by
    induction i generalizing s b with
    | zero => simp [cost]
    | succ i ih =>
      rw [pow_succ', sum_triples]
      have block (j : ℕ) :
          (∑ t ∈ Finset.range (3^i), cost (i+1) (3*s*(3*t+j)+b)) =
            7^i * (w (3*s*j+b) * v (p (3*s*j+b))) := by
        let x := 3*s*j+b
        have hx : ¬ 3 ∣ x := by dsimp [x]; rw [mul_assoc]; omega
        obtain ⟨_, hpu, hwu, _⟩ := data x hx
        have eqterm (t : ℕ) : cost (i+1) (3*s*(3*t+j)+b) =
            w x * cost i (3*(w x*s)*t+p x) := by
          have he : 3*s*(3*t+j)+b = 9*s*t+x := by dsimp [x]; ring
          change w _ * cost i (p _) = _
          rw [he,(shift s x t hx).1,(shift s x t hx).2]
        rw [Finset.sum_congr rfl (fun t _ => eqterm t), ← Finset.mul_sum,
          ih _ _ (fun h => (Nat.prime_three.dvd_mul.mp h).elim hwu hs) hpu]
        ring
      rw [Finset.sum_congr rfl (fun j _ => block j), ← Finset.mul_sum, mass s b hs hb,
        pow_succ]
      ring
  have trajectory (i n : ℕ) (hn : ¬ 3 ∣ n) :
      ∃ u, 0 < u ∧ ¬ 3 ∣ u ∧ ReflTransGen Step u n ∧ 3^i*u ≤ cost i n * n := by
    induction i generalizing n with
    | zero => refine ⟨n, by omega, hn, .refl, ?_⟩; simp [cost, v]; split_ifs <;> omega
    | succ i ih =>
      obtain ⟨_,hu,_,e,hw,he⟩ := data n hn
      obtain ⟨u,hpos,h3,path,hbound⟩ := ih (p n) hu
      refine ⟨u,hpos,h3,path.trans ((halve_pow e n).head (Or.inl (hw ▸ he).symm)), ?_⟩
      change 3^(i+1)*u ≤ (w n * cost i (p n))*n
      calc
        _ = 3*(3^i*u) := by ring
        _ ≤ 3*(cost i (p n)*p n) := by gcongr
        _ = cost i (p n)*(3*p n) := by ring
        _ ≤ cost i (p n)*(w n*n) := Nat.mul_le_mul_left _ (he ▸ Nat.le_succ _)
        _ = _ := by ring
  classical
  let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  let S := (Finset.range (3^k)).filter (fun t => bad (3*t+b))
  change 3^k*S.card ≤ v b * 7^k
  calc
    _ = ∑ _t ∈ S, 3^k := by simp [mul_comm]
    _ ≤ ∑ t ∈ S, cost k (3*t+b) := by
      apply Finset.sum_le_sum
      intro t ht
      have hbad := (Finset.mem_filter.mp (show t ∈ S from ht)).2
      obtain ⟨u, hpos, hunit, path, bound⟩ := trajectory k (3*t+b) (by omega)
      have hle : 3*t+b ≤ u := by
        by_contra! hlt
        exact hbad ⟨u, hpos, hlt, hunit, path⟩
      exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hle).trans bound) (by omega)
    _ ≤ ∑ t ∈ Finset.range (3^k), cost k (3*t+b) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simpa [mul_comm] using moment k 1 b (by decide) hb

/-- The block estimate on each progression modulo 243, uniformly in its
starting point.  The six exceptional classes are included. -/
theorem count_without_descent_mod243 (k b : ℕ) (hb : ¬ 3 ∣ b) :
    let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
    open Classical in
    3^(k+4) * ((Finset.range (3^k)).filter (fun t => bad (243*t+b))).card ≤
      (if b % 3 = 1 then 1 else 2) * 7^(k+4) := by
  classical
  let bad (n : ℕ) := ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  let S := (Finset.range (3^k)).filter (fun t => bad (243*t+b))
  let T := (Finset.range (3^(k+4))).filter (fun t => bad (3*t+b))
  have card : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun t => 81*t)
    · intro t ht
      obtain ⟨ht,hb'⟩ := Finset.mem_filter.mp (show t ∈ S from ht)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have := Finset.mem_range.mp ht
        rw [pow_add]; norm_num; omega
      · change bad (3*(81*t)+b)
        rwa [← mul_assoc]
    · intro x hx y hy h
      change 81*x=81*y at h
      omega
  exact (Nat.mul_le_mul_left _ card).trans (count_without_descent (k+4) b hb)

private theorem reachable_along {m n : ℕ} (p : ReflTransGen Step m n)
    (h : ∃ k, m ∈ reach k) : ∃ k, n ∈ reach k := by
  induction p with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,_,hk,step⟩

/-- Each admissible class modulo 243 contains arbitrarily large targets
reachable from 1. The paths first repeat x ↦ 3*x+1 and then halve. -/
theorem unbounded_reachable_in_class (r : Fin 243) (hr : ¬ 3 ∣ r.val) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ n%243 = r.val ∧ ∃ k, n ∈ reach k := by
  have powers : ∀ a : Fin 243, ¬ 3 ∣ a.val → ∃ e : Fin 162,
      (2^(e.val+1)*a.val+1)%243=0 := by decide +kernel
  obtain ⟨e,he⟩ := powers r hr
  have seed (j : ℕ) : ∃ x : ℕ, j ≤ x ∧ 2*x+1=3^(j+1) ∧ ∃ k, x ∈ reach k := by
    induction j with
    | zero => exact ⟨1, by decide, by decide, 0, rfl⟩
    | succ j ih =>
      obtain ⟨x,hx,ha,k,hk⟩ := ih
      refine ⟨3*x+1,by omega,?_,k+1,x,hk,Or.inl rfl⟩
      rw [pow_succ (n := j+1), ← ha]; ring
  have lift (d : ℕ) : ∃ N u : ℕ, 5 ≤ N ∧ L ≤ u ∧ 2^(d+1)*u+1=3^N := by
    induction d with
    | zero =>
      obtain ⟨x,hx,he,_⟩ := seed (L+4)
      exact ⟨L+4+1,x,by omega,by omega,he⟩
    | succ d ih =>
      obtain ⟨N,u,hN,hu,h⟩ := ih
      refine ⟨N+N,2^d*u^2+u,by omega,by omega,?_⟩
      rw [pow_add 3 N N,← h]
      ring
  obtain ⟨N,u,hN,hu,h⟩ := lift e.val
  refine ⟨u,hu,?_,?_⟩
  · have hd : 243 ∣ 3^N := by
      change 3^5 ∣ 3^N
      exact pow_dvd_pow 3 hN
    have hm : 2^(e.val+1)*u+1 ≡ 2^(e.val+1)*r.val+1 [MOD 243] := by
      change _ % 243 = _ % 243
      rw [h, Nat.mod_eq_zero_of_dvd hd, he]
    have hc : Nat.Coprime 243 (2^(e.val+1)) :=
      (by decide : Nat.Coprime 243 2).pow_right _
    have hc' := Nat.ModEq.cancel_left_of_coprime hc (hm.add_right_cancel' 1)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using hc'
  · obtain ⟨x,_,hx,hreach⟩ := seed (N-1)
    rw [show N-1+1=N by omega, ← h, pow_succ'] at hx
    have hx' : x=2^e.val*u := by rw [mul_assoc] at hx; omega
    exact reachable_along (halve_pow e u) (hx' ▸ hreach)

/-- A ternary sieve certifies descent for all exceptional targets up to a million. -/
private theorem exceptional_below (n : ℕ) (hn : 1 < n) (hbound : n ≤ 1000000)
    (hr : n % 243 ∈ [1,41,122,149,176,203]) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let exponent (x : ℕ) : ℕ := if x%9 ∈ [4,7] then 0 else if x%9 ∈ [2,8] then 1
    else if x%9 = 1 then 2 else 3
  let check (b : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun _ => false) (fun _ prev x =>
    let z := 2^(exponent x)*x
    let y := (z-1)/3
    decide (3*y+1 = z) && (decide (0 < y ∧ y < b ∧ ¬ 3 ∣ y) || prev y))
  have sound (b i x : ℕ) (h : check b i x = true) :
      ∃ m : ℕ, 0 < m ∧ m < b ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m x := by
    induction i generalizing x with
    | zero => contradiction
    | succ i ih =>
      let y := (2^(exponent x)*x-1)/3
      change (decide (3*y+1 = 2^(exponent x)*x) &&
        (decide (0 < y ∧ y < b ∧ ¬ 3 ∣ y) || check b i y)) = true at h
      obtain ⟨he,h'⟩ := Bool.and_eq_true_iff.mp h
      have path : ReflTransGen Step y x :=
        (halve_pow (exponent x) x).head (Or.inl (of_decide_eq_true he).symm)
      rcases Bool.or_eq_true_iff.mp h' with h₁ | h₂
      · obtain ⟨hp,hl,hu⟩ := of_decide_eq_true h₁
        exact ⟨y,hp,hl,hu,path⟩
      · obtain ⟨m,hp,hl,hu,hm⟩ := ih y h₂
        exact ⟨m,hp,hl,hu,hm.trans path⟩
  -- Try the same inverse moves simultaneously on an entire progression.
  let probe (S B : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false)
    (fun _ prev s b => decide (s ≤ S ∧ 0 < b ∧ b < B ∧ 3 ∣ s ∧ ¬ 3 ∣ b) ||
      (let w := 2^exponent b
       let u := w*s/3
       let v := (w*b-1)/3
       decide (3*u=w*s ∧ 3*v+1=w*b) && prev u v))
  let smaller (n : ℕ) := ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n
  have probe_sound (S B i s b t : ℕ) (h : probe S B i s b = true) :
      ∃ m : ℕ, 0 < m ∧ m < S*t+B ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m (s*t+b) := by
    induction i generalizing s b with
    | zero => contradiction
    | succ i ih =>
      let w := 2^exponent b
      let u := w*s/3
      let v := (w*b-1)/3
      change (decide (s ≤ S ∧ 0 < b ∧ b < B ∧ 3 ∣ s ∧ ¬ 3 ∣ b) ||
        (decide (3*u=w*s ∧ 3*v+1=w*b) && probe S B i u v)) = true at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨hs,hp,hl,hd,hu⟩ := of_decide_eq_true h
        exact ⟨s*t+b,by omega,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hs) hl,
          fun d => hu ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd t)).mpr d),.refl⟩
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hs,hb⟩ := of_decide_eq_true h₁
        obtain ⟨m,hp,hl,hu,path⟩ := ih u v h₂
        exact ⟨m,hp,hl,hu,path.trans (affine_step s b u v (exponent b) t hs hb)⟩
  -- Split an undecided progression into its three ternary lifts. After eight
  -- splits its spacing exceeds one million, so at most its first term matters.
  let cover : ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun s b => decide (1000000 < s) &&
      (decide (b ≤ 1 ∨ 1000000 < b) || check b 32 b))
    (fun _ prev s b => probe s b 14 s b ||
      (prev (3*s) b && prev (3*s) (s+b) && prev (3*s) (2*s+b)))
  have cover_sound (i s b t : ℕ) (hp : 1 < s*t+b) (hl : s*t+b ≤ 1000000)
      (h : cover i s b = true) : smaller (s*t+b) := by
    induction i generalizing s b t with
    | zero =>
      obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp h
      have hS : 1000000 < s := of_decide_eq_true hs
      have ht : t=0 := by
        by_contra! ht
        have := Nat.mul_le_mul_left s (show 1 ≤ t by omega)
        simp only [mul_one] at this
        omega
      subst t
      simp only [mul_zero,zero_add] at hp hl ⊢
      exact sound b 32 b ((Bool.or_eq_true_iff.mp hb).resolve_left
        (by simp [hp.not_ge,not_lt_of_ge hl]))
    | succ i ih =>
      rcases Bool.or_eq_true_iff.mp h with ha | hd
      · exact probe_sound s b 14 s b t ha
      · obtain ⟨hab,hc⟩ := Bool.and_eq_true_iff.mp hd
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
        have ht := Nat.mod_add_div t 3
        rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h | h | h
        · have he : s*t+b = (3*s)*(t/3)+b := by
            rw [h] at ht; linear_combination s*(-ht)
          rw [he] at hp hl ⊢
          exact ih _ _ _ hp hl ha
        · have he : s*t+b = (3*s)*(t/3)+(s+b) := by
            rw [h] at ht; linear_combination s*(-ht)
          rw [he] at hp hl ⊢
          exact ih _ _ _ hp hl hb
        · have he : s*t+b = (3*s)*(t/3)+(2*s+b) := by
            rw [h] at ht; linear_combination s*(-ht)
          rw [he] at hp hl ⊢
          exact ih _ _ _ hp hl hc
  have table : ∀ r ∈ [1,41,122,149,176,203], cover 8 243 r = true := by decide +kernel
  have hrep : 243*(n/243)+n%243=n := by omega
  have result := cover_sound 8 243 (n%243) (n/243) (by rwa [hrep]) (by rwa [hrep]) (table _ hr)
  rwa [hrep] at result

private theorem reach_of_descent (N : ℕ) (D : ∀ n, 1 < n → n ≤ N → ¬ 3 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n)
    (n : ℕ) (hn : 0 < n) (hN : n ≤ N) (hu : ¬ 3 ∣ n) : ∃ k, n ∈ reach k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases base : n = 1
    · exact ⟨0,base⟩
    obtain ⟨m,hp,hl,hu',path⟩ := D n (by omega) hN hu
    have h := ih m hl hp (by omega) hu'
    exact reachable_along path h

/-- Unconditional reachability throughout the first million positive integers
coprime to 3, including all six exceptional residues. -/
theorem reach_below_million (n : ℕ) (hn : 0 < n) (hN : n ≤ 1000000) (hu : ¬ 3 ∣ n) :
    ∃ k, n ∈ reach k := by
  apply reach_of_descent 1000000 _ n hn hN hu
  intro x hp hmax hunit
  by_cases hr : x % 243 ∈ [1,41,122,149,176,203]
  · exact exceptional_below x hp hmax hr
  · exact descent x hunit hr

/-- Descent in the exceptional class containing the starting value, above
the verified interval. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n % 243 = 1 →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

/-- Descent in the five other exceptional classes above the verified interval. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → n % 243 ∈ [41, 122, 149, 176, 203] →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a125731.main := by
  intro h1 h2 n hn hunit
  have hreach : ∃ k, n ∈ reach k := by
    apply reach_of_descent n _ n hn (le_refl n) hunit
    intro x hp _ hu
    by_cases hr : x % 243 ∈ [1,41,122,149,176,203]
    · by_cases hmax : x ≤ 1000000
      · exact exceptional_below x hp hmax hr
      rcases List.mem_cons.mp hr with h | h
      · exact h1 x (by omega) h
      · exact h2 x (by omega) h
    · exact descent x hu hr
  simp [a, hreach]

end OMA.R_oeis_a125731_R1
