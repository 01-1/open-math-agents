import OMAStatements.S_mo_448792

namespace OMA.X_mo_448792

open OMA.S_mo_448792

private def enc (x : GF9) : ℕ := 3 * x.1.val + x.2.val

private def add9 (a b : ℕ) : ℕ :=
  3 * ((a / 3 + b / 3) % 3) + (a % 3 + b % 3) % 3

private def prod9 (a b : ℕ) : ℕ :=
  3 * ((a / 3 * (b / 3) + 2 * (a % 3) * (b % 3)) % 3) +
    (a / 3 * (b % 3) + a % 3 * (b / 3)) % 3

private def recip9 (a : ℕ) : ℕ :=
  let x := a / 3
  let y := a % 3
  let n := (x * x + y * y) % 3
  3 * ((x * n) % 3) + (2 * y * n) % 3

private theorem enc_lt : ∀ a : GF9, enc a < 9 := by decide +kernel

private theorem enc_zero : ∀ a : GF9, enc a = 0 ↔ a = 0 := by decide +kernel

private theorem enc_injective : Function.Injective enc := by decide +kernel

private theorem enc_add : ∀ a b : GF9, enc (a + b) = add9 (enc a) (enc b) := by decide +kernel

private theorem enc_prod : ∀ a b : GF9, enc (mul9 a b) = prod9 (enc a) (enc b) :=
  by decide +kernel

private theorem enc_recip : ∀ a : GF9, enc (inv9 a) = recip9 (enc a) := by decide +kernel

private def encPoint : Option GF9 → ℕ
  | none => 9
  | some x => enc x

private theorem encPoint_injective : Function.Injective encPoint := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (not_lt_of_ge (show 9 ≤ enc b from h.le) (enc_lt b)).elim
  | some a =>
    cases b with
    | none => exact (not_lt_of_ge (show 9 ≤ enc a from h.ge) (enc_lt a)).elim
    | some b => exact congrArg some (enc_injective h)

private def mobN (a b c d x : ℕ) : ℕ :=
  let u := if x = 9 then a else add9 (prod9 a x) b
  let v := if x = 9 then c else add9 (prod9 c x) d
  if v = 0 then 9 else prod9 u (recip9 v)

private theorem enc_mob (a b c d : GF9) (p : Option GF9) :
    encPoint (mob a b c d p) = mobN (enc a) (enc b) (enc c) (enc d) (encPoint p) := by
  cases p with
  | none =>
    change encPoint (if c = 0 then none else some (mul9 a (inv9 c))) =
      if enc c = 0 then 9 else prod9 (enc a) (recip9 (enc c))
    by_cases hc : c = 0
    · rw [if_pos hc, if_pos ((enc_zero c).2 hc)]
      rfl
    · rw [if_neg hc, if_neg (mt (enc_zero c).1 hc)]
      change enc (mul9 a (inv9 c)) = _
      rw [enc_prod, enc_recip]
  | some z =>
    simp only [mob, encPoint, mobN, (enc_lt z).ne, if_false, ← enc_prod, ← enc_add, enc_zero]
    split_ifs
    · rfl
    · change enc (mul9 (mul9 a z + b) (inv9 (mul9 c z + d))) = _
      rw [enc_prod, enc_recip]

private theorem period_iff (f : Option GF9 → Option GF9) (p : Option GF9) :
    (f^[3] p = p) ↔ period f p = 1 ∨ period f p = 3 := by
  have hr : (List.range 10).map (· + 1) = [1,2,3,4,5,6,7,8,9,10] := by decide
  unfold period
  rw [hr]
  by_cases h1 : f^[1] p = p
  · have h1' : f p = p := h1
    have h3 : f^[3] p = p := by change f (f (f p)) = p; rw [h1', h1', h1']
    simp [h1', h3]
  by_cases h2 : f^[2] p = p
  · have h3 : f^[3] p ≠ p := by
      intro h
      apply h1
      change f (f p) = p at h2
      change f (f (f p)) = p at h
      rwa [h2] at h
    simp only [List.find?_cons, h1, h2, h3, decide_false, decide_true, Option.getD_some]
    decide
  by_cases h3 : f^[3] p = p
  · simp only [List.find?_cons, h1, h2, h3, decide_false, decide_true, Option.getD_some]
    decide
  simp only [List.find?_cons, h1, h2, h3, decide_false, List.find?_nil]
  repeat first | decide | split

private theorem four_fixed (f : Option GF9 → Option GF9) (h : HasType136 f) :
    (points.filter fun p ↦ decide (f^[3] p = p)).length = 4 := by
  change (points.map (period f)).Perm _ at h
  let good (n : ℕ) : Bool := decide (n = 1 ∨ n = 3)
  have heq : (fun p ↦ decide (f^[3] p = p)) = good ∘ period f := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simpa only [good, Function.comp_apply, decide_eq_true_eq] using period_iff f p
  have hh := (h.filter good).length_eq
  rw [List.filter_map, List.length_map, ← heq] at hh
  exact hh

private def fixedN (a b c d : ℕ) : ℕ :=
  let f := mobN a b c d
  ([9,0,1,2,3,4,5,6,7,8].filter fun x ↦ f (f (f x)) == x).length

private theorem fixed_eq (a b c d : GF9) :
    (points.filter fun p ↦ decide ((mob a b c d)^[3] p = p)).length =
      fixedN (enc a) (enc b) (enc c) (enc d) := by
  let f := mob a b c d
  let g := mobN (enc a) (enc b) (enc c) (enc d)
  have hmap : points.map encPoint = [9,0,1,2,3,4,5,6,7,8] := by decide +kernel
  have h : (fun x ↦ g (g (g x)) == x) ∘ encPoint =
      (fun p ↦ decide (f^[3] p = p)) := by
    funext p
    change (g (g (g (encPoint p))) == encPoint p) = decide (f (f (f p)) = p)
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    have hstep (z : Option GF9) : g (encPoint z) = encPoint (f z) :=
      (enc_mob a b c d z).symm
    rw [hstep, hstep, hstep]
    exact encPoint_injective.eq_iff
  change _ = ([9,0,1,2,3,4,5,6,7,8].filter fun x ↦ g (g (g x)) == x).length
  rw [← hmap, List.filter_map, List.length_map, h]

private theorem scale_mul (k a x : GF9) :
    mul9 (mul9 k a) x = mul9 k (mul9 a x) := by
  apply Prod.ext <;> simp only [mul9] <;> ring

private theorem scale_add (k a b : GF9) :
    mul9 k a + mul9 k b = mul9 k (a + b) := by
  apply Prod.ext <;> simp only [mul9, Prod.fst_add, Prod.snd_add] <;> ring

private theorem mul_comm9 (a b : GF9) : mul9 a b = mul9 b a := by
  apply Prod.ext <;> simp only [mul9] <;> ring

private theorem mul_one9 (a : GF9) : mul9 a (1, 0) = a := by
  apply Prod.ext <;> simp [mul9]

private theorem scale_zero : ∀ k x : GF9, k ≠ 0 → (mul9 k x = 0 ↔ x = 0) :=
  by decide +kernel

private theorem normalize : ∀ a : GF9, a ≠ 0 →
    inv9 a ≠ 0 ∧ mul9 (inv9 a) a = (1, 0) := by decide +kernel

private theorem mul_cancel9 {a b v : GF9} (hv : v ≠ 0)
    (he : mul9 a v = mul9 b v) : a = b := by
  have heq := congrArg (fun z ↦ mul9 z (inv9 v)) he
  have hi := (normalize v hv).2
  rw [mul_comm9 (inv9 v) v] at hi
  simpa only [scale_mul, hi, mul_one9] using heq

private theorem scale_div (k u v : GF9) (hk : k ≠ 0) :
    mul9 (mul9 k u) (inv9 (mul9 k v)) = mul9 u (inv9 v) := by
  by_cases hv : v = 0
  · subst v
    apply Prod.ext <;> simp [mul9, inv9]
  have hv' : mul9 k v ≠ 0 := mt (scale_zero k v hk).1 hv
  have hh := (normalize (mul9 k v) hv').2
  have he : mul9 k (inv9 (mul9 k v)) = inv9 v := by
    apply mul_cancel9 hv
    rw [mul_comm9 k (inv9 (mul9 k v)), scale_mul, hh, (normalize v hv).2]
  rw [mul_comm9 k u, scale_mul, he]

private theorem scale (k a b c d : GF9) (hk : k ≠ 0) :
    mob (mul9 k a) (mul9 k b) (mul9 k c) (mul9 k d) = mob a b c d := by
  funext p
  cases p with
  | none => simp only [mob, scale_zero k _ hk, scale_div k _ _ hk]
  | some x => simp only [mob, scale_mul, scale_add, scale_zero k _ hk, scale_div k _ _ hk]

private def countFix (f : Option GF9 → Option GF9) : ℕ :=
  (points.filter fun p ↦ decide (f^[3] p = p)).length

private theorem count_conjugate (e : Option GF9 → Option GF9)
    (hi : Function.Injective e) (hs : Function.Surjective e)
    (f g : Option GF9 → Option GF9) (he : ∀ p, e (f p) = g (e p)) :
    countFix f = countFix g := by
  have hn : points.Nodup := by decide +kernel
  have hp : ∀ p : Option GF9, p ∈ points := by decide +kernel
  have hlist : (points.map e).Perm points :=
    (List.perm_ext_iff_of_nodup (hn.map hi) hn).2
      (fun p ↦ ⟨fun _ ↦ hp p, fun _ ↦ by
        obtain ⟨q, rfl⟩ := hs p
        exact List.mem_map.2 ⟨q, hp q, rfl⟩⟩)
  have hfun : (fun p ↦ decide (g^[3] p = p)) ∘ e = fun p ↦ decide (f^[3] p = p) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    change g (g (g (e p))) = e p ↔ f (f (f p)) = p
    rw [← he, ← he, ← he]
    exact hi.eq_iff
  have h := (hlist.filter fun p ↦ decide (g^[3] p = p)).length_eq
  rw [List.filter_map, List.length_map, hfun] at h
  exact h

private def shift (d : GF9) (p : Option GF9) : Option GF9 :=
  p.map (· + d)

private theorem shift_inv (d : GF9) : Function.LeftInverse (shift (-d)) (shift d) := by
  intro p
  cases p <;> simp [shift]

private theorem shift_surj (d : GF9) : Function.Surjective (shift d) := by
  intro p
  refine ⟨shift (-d) p, ?_⟩
  simpa only [neg_neg] using shift_inv (-d) p

private theorem add_scale (a b c : GF9) :
    mul9 (a + b) c = mul9 a c + mul9 b c := by
  apply Prod.ext <;> simp only [mul9, Prod.fst_add, Prod.snd_add] <;> ring

private theorem one_mul9 (a : GF9) : mul9 (1, 0) a = a := by
  rw [mul_comm9, mul_one9]

private theorem shift_mob (a b d : GF9) (p : Option GF9) :
    shift d (mob a b (1, 0) d p) =
      mob (a + d) (b - mul9 a d) (1, 0) 0 (shift d p) := by
  have h1 : ((1, 0) : GF9) ≠ 0 := by decide
  have inv1 : inv9 (1, 0) = (1, 0) := by decide
  cases p with
  | none => simp only [shift, Option.map_none, mob, if_neg h1, inv1, mul_one9, Option.map_some]
  | some z =>
    simp only [shift, Option.map_some, mob, one_mul9, add_zero]
    by_cases hz : z + d = 0
    · rw [if_pos hz, if_pos hz]
      rfl
    · rw [if_neg hz, if_neg hz]
      simp only [Option.map_some, Option.some.injEq]
      have hnum : mul9 (a + d) (z + d) + (b - mul9 a d) =
          (mul9 a z + b) + mul9 d (z + d) := by
        apply Prod.ext
        · simp only [mul9, Prod.fst_add, Prod.snd_add, Prod.fst_sub]; ring
        · simp only [mul9, Prod.fst_add, Prod.snd_add, Prod.snd_sub]; ring
      have hi := (normalize (z + d) hz).2
      rw [mul_comm9 (inv9 (z + d)) (z + d)] at hi
      rw [hnum, add_scale (mul9 a z + b) (mul9 d (z + d)), scale_mul d (z + d), hi, mul_one9]

private def rowCheck (a : ℕ) : Bool :=
  (List.range 9).all fun b ↦
    fixedN a b 3 0 != 4 && fixedN a b 0 3 != 4

private theorem row_0 : rowCheck 0 = true := by decide +kernel
private theorem row_1 : rowCheck 1 = true := by decide +kernel
private theorem row_2 : rowCheck 2 = true := by decide +kernel
private theorem row_3 : rowCheck 3 = true := by decide +kernel
private theorem row_4 : rowCheck 4 = true := by decide +kernel
private theorem row_5 : rowCheck 5 = true := by decide +kernel
private theorem row_6 : rowCheck 6 = true := by decide +kernel
private theorem row_7 : rowCheck 7 = true := by decide +kernel
private theorem row_8 : rowCheck 8 = true := by decide +kernel

private theorem rows (a : ℕ) (ha : a < 9) : rowCheck a = true := by
  interval_cases a
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8

private theorem normal_counts (a b : GF9) :
    countFix (mob a b (1, 0) 0) ≠ 4 ∧ countFix (mob a b 0 (1, 0)) ≠ 4 := by
  have hr := List.all_eq_true.1 (rows (enc a) (enc_lt a)) (enc b)
    (List.mem_range.2 (enc_lt b))
  have he : (fixedN (enc a) (enc b) 3 0 ≠ 4) ∧ (fixedN (enc a) (enc b) 0 3 ≠ 4) := by
    simpa using hr
  exact ⟨fun h ↦ he.1 ((fixed_eq a b (1, 0) 0).symm.trans h),
    fun h ↦ he.2 ((fixed_eq a b 0 (1, 0)).symm.trans h)⟩

private theorem zero_count (a b : GF9) : countFix (mob a b 0 0) ≠ 4 := by
  have hm : mob a b 0 0 = fun _ ↦ none := by
    funext p
    cases p with
    | none => simp [mob]
    | some z => cases z; simp [mob, mul9]
  rw [hm]
  decide +kernel

private theorem mul_zero9 (k : GF9) : mul9 k 0 = 0 := by
  apply Prod.ext <;> simp [mul9]

private theorem no_four (a b c d : GF9) : countFix (mob a b c d) ≠ 4 := by
  by_cases hc : c = 0
  · subst c
    by_cases hd : d = 0
    · subst d
      exact zero_count a b
    · obtain ⟨hi, hscale⟩ := normalize d hd
      have he := scale (inv9 d) a b 0 d hi
      rw [mul_zero9, hscale] at he
      rw [← he]
      exact (normal_counts _ _).2
  · obtain ⟨hi, hscale⟩ := normalize c hc
    have he := scale (inv9 c) a b c d hi
    rw [hscale] at he
    rw [← he]
    let u := mul9 (inv9 c) a
    let v := mul9 (inv9 c) b
    let w := mul9 (inv9 c) d
    have hconj := count_conjugate (shift w) (shift_inv w).injective (shift_surj w)
      (mob u v (1, 0) w) (mob (u + w) (v - mul9 u w) (1, 0) 0) (shift_mob u v w)
    exact fun h ↦ (normal_counts _ _).1 (hconj.symm.trans h)

local instance (f : Option GF9 → Option GF9) : Decidable (HasType136 f) := by
  unfold HasType136
  infer_instance

set_option maxHeartbeats 0 in
theorem result : type_of% @OMA.S_mo_448792.main := by
  constructor
  · decide +kernel
  · intro a b c d _ ht
    exact no_four a b c d (four_fixed _ ht)

end OMA.X_mo_448792

theorem OMA.solution : type_of% @OMA.S_mo_448792.main := OMA.X_mo_448792.result
