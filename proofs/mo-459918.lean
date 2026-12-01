import OMAStatements.S_mo_459918

open OMA.S_mo_459918 Cardinal

private abbrev ProdZ := ∀ n : ℕ, ZMod (2 ^ (n + 1))

private def isTorsion (x : ProdZ) : Prop :=
  ∃ k : ℕ, (2 ^ k) • x = 0

private def T : AddSubgroup ProdZ where
  carrier := {x | isTorsion x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨max kx ky, ?_⟩
    have h1 : (2 ^ max kx ky) • x = 0 := by
      have : max kx ky = (max kx ky - kx) + kx := by omega
      rw [this, pow_add, mul_smul, hkx, smul_zero]
    have h2 : (2 ^ max kx ky) • y = 0 := by
      have : max kx ky = (max kx ky - ky) + ky := by omega
      rw [this, pow_add, mul_smul, hky, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

private def B : AddSubgroup T where
  carrier := {x | Set.Finite {n : ℕ | x.1 n ≠ 0}}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine (hx.union hy).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_add, Pi.add_apply, ne_eq] at hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    by_contra h
    push Not at h
    exact hn (by simp [h.1, h.2])
  neg_mem' := by
    intro x hx
    simpa using hx

private instance : Countable B := by
  let toFun : B → (ℕ →₀ ℕ) := fun x =>
    have hx : {n | x.1.1 n ≠ 0}.Finite := x.2
    { support := hx.toFinset
      toFun := fun n => (x.1.1 n).val
      mem_support_toFun := fun n => by
        rw [hx.mem_toFinset]
        change x.1.1 n ≠ 0 ↔ (x.1.1 n).val ≠ 0
        constructor
        · intro h hn
          exact h (ZMod.val_injective _ (by simpa using hn))
        · intro h hn
          exact h (by simp [hn]) }
  refine Function.Injective.countable (f := toFun) ?_
  intro x y hxy
  ext n
  have hval : (toFun x) n = (toFun y) n := congrArg (fun f => f n) hxy
  exact ZMod.val_injective _ hval

private abbrev D := T ⧸ B

private noncomputable def piD : T →+ D := QuotientAddGroup.mk' B

private noncomputable def G_sub : AddSubgroup (T × D) :=
  (piD.comp (AddMonoidHom.fst T D) - (nsmulAddMonoidHom 2).comp (AddMonoidHom.snd T D)).ker

private abbrev G := ↥G_sub

private lemma mem_G_iff (p : T × D) : p ∈ G_sub ↔ piD p.1 = 2 • p.2 := by
  simp [G_sub, AddMonoidHom.mem_ker, sub_eq_zero]

private lemma G_isPrimary : IsPrimary 2 G := by
  rintro ⟨⟨t, d⟩, htd⟩
  rcases t.2 with ⟨kt, hkt⟩
  obtain ⟨⟨s, hs⟩, rfl⟩ := QuotientAddGroup.mk'_surjective B d
  have ⟨ks, hks⟩ := hs
  refine ⟨max kt ks, ?_⟩
  ext1
  ext1
  · change (2 ^ max kt ks) • t = 0
    have hkt' : (2 ^ kt) • t = 0 := Subtype.ext hkt
    have hpow : 2 ^ max kt ks = 2 ^ (max kt ks - kt) * 2 ^ kt := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_left kt ks)]
    rw [hpow, mul_smul, hkt', smul_zero]
  · change (2 ^ max kt ks) • (piD ⟨s, hs⟩) = 0
    rw [← map_nsmul]
    have h0 : (2 ^ max kt ks) • (⟨s, hs⟩ : T) = 0 := by
      ext m
      change (2 ^ max kt ks) • s m = 0
      have hpow : 2 ^ max kt ks = 2 ^ (max kt ks - ks) * 2 ^ ks := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right kt ks)]
      rw [hpow, mul_smul]
      have hsm := congrArg (fun f : ProdZ => f m) hks
      simp only [Pi.smul_apply, Pi.zero_apply] at hsm
      rw [hsm, smul_zero]
    rw [h0, map_zero]

private lemma ZMod_pow_dvd_of_pow_mul_eq_zero {m k : ℕ} (hk : k ≤ m + 1) (a : ZMod (2 ^ (m + 1)))
    (ha : (2 ^ k) • a = 0) : 2 ^ (m + 1 - k) ∣ a.val := by
  have hdiv : 2 ^ (m + 1) ∣ 2 ^ k * a.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul] using ha
  rcases hdiv with ⟨q, hq⟩
  have hpow : 2 ^ (m + 1) = 2 ^ k * 2 ^ (m + 1 - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hq2 : 2 ^ k * a.val = 2 ^ k * (2 ^ (m + 1 - k) * q) := by
    calc 2 ^ k * a.val = 2 ^ (m + 1) * q := hq
      _ = 2 ^ k * 2 ^ (m + 1 - k) * q := by rw [hpow]
      _ = 2 ^ k * (2 ^ (m + 1 - k) * q) := mul_assoc _ _ _
  have hq' : 2 ^ (m + 1 - k) * q = a.val :=
    (mul_left_cancel₀ (pow_ne_zero k two_ne_zero) hq2).symm
  exact ⟨q, hq'.symm⟩

private lemma T_split_pow (n : ℕ) (t : T) : ∃ (t' : T) (b : B), t = b.1 + (2 ^ n) • t' := by
  rcases t with ⟨t, kt, hkt⟩
  let t' : ProdZ := fun m =>
    if hm : n + kt ≤ m then ((t m).val / 2 ^ n : ℕ) else 0
  have ht'_spec : ∀ m, n + kt ≤ m → (2 ^ n) • t' m = t m := by
    intro m hm
    simp only [t', dif_pos hm, nsmul_eq_mul]
    have hktm : (2 ^ kt) • t m = 0 := congrArg (fun f : ProdZ => f m) hkt
    have hdvd1 : 2 ^ (m + 1 - kt) ∣ (t m).val :=
      ZMod_pow_dvd_of_pow_mul_eq_zero (by omega) (t m) hktm
    have hdvd2 : 2 ^ n ∣ (t m).val :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd1
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd2, ZMod.natCast_zmod_val]
  have ht'_tor : isTorsion t' := by
    refine ⟨n + kt, ?_⟩
    ext m
    simp only [Pi.smul_apply, Pi.zero_apply]
    by_cases hm : n + kt ≤ m
    · have hpow : 2 ^ (n + kt) = 2 ^ kt * 2 ^ n := by rw [Nat.add_comm, pow_add]
      rw [hpow, mul_smul, ht'_spec m hm]
      exact congrArg (fun f : ProdZ => f m) hkt
    · simp [t', hm]
  let T' : T := ⟨t', ht'_tor⟩
  let bT : T := ⟨t, ⟨kt, hkt⟩⟩ - (2 ^ n) • T'
  have hb : bT ∈ B := by
    refine (Set.finite_lt_nat (n + kt)).subset ?_
    intro m hm
    simp only [bT, Set.mem_ofPred_eq, AddSubgroup.coe_sub, AddSubmonoidClass.coe_nsmul,
      Pi.sub_apply, Pi.smul_apply, ne_eq] at hm
    by_contra hlt
    have hspec := ht'_spec m (Nat.le_of_not_lt hlt)
    change (2 ^ n) • T'.1 m = t m at hspec
    exact hm (by rw [hspec, sub_self])
  refine ⟨T', ⟨bT, hb⟩, ?_⟩
  simp [bT]

private lemma T_div_B_divisible (n : ℕ) (d : D) : ∃ d' : D, 2 ^ n • d' = d := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective B d
  obtain ⟨t', b, ht⟩ := T_split_pow n t
  refine ⟨piD t', ?_⟩
  rw [← map_nsmul, eq_comm]
  change piD t = piD ((2 ^ n) • t')
  conv_lhs => rw [ht]
  rw [map_add]
  have hb0 : piD b.1 = 0 := (QuotientAddGroup.eq_zero_iff b.1).mpr b.2
  rw [hb0, zero_add]

private def V_sub : AddSubgroup G where
  carrier := {g | g.1.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1.1 + b.1.1 = 0
    rw [show a.1.1 = 0 from ha, show b.1.1 = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change -a.1.1 = 0
    rw [show a.1.1 = 0 from ha, neg_zero]

private lemma two_smul_V_sub : ∀ g ∈ V_sub, (2 : ℕ) • g = 0 := by
  rintro ⟨⟨t, d⟩, htd⟩ ht
  change t = 0 at ht
  rw [mem_G_iff, ht, map_zero] at htd
  ext1
  ext1
  · simp [ht]
  · exact htd.symm

private lemma V_sub_le_omegaSub : V_sub ≤ omegaSub 2 G := by
  intro ⟨⟨t, d⟩, htd⟩ ht
  change t = 0 at ht
  rw [mem_G_iff, ht, map_zero] at htd
  rw [omegaSub, AddSubgroup.mem_iInf]
  intro n
  obtain ⟨d', hd'⟩ := T_div_B_divisible n d
  obtain ⟨⟨s, hs⟩, rfl⟩ := QuotientAddGroup.mk'_surjective B d'
  have h2s_tor : (2 ^ n) • (2 • (⟨s, hs⟩ : T)) ∈ B := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change piD ((2 ^ n) • (2 • ⟨s, hs⟩)) = 0
    rw [map_nsmul, map_nsmul, smul_comm]
    change 2 • ((2 ^ n) • QuotientAddGroup.mk' B ⟨s, hs⟩) = 0
    rw [hd', ← htd]
  let S : Set ℕ := {m : ℕ | ((2 ^ n) • (2 • s)) m ≠ 0}
  have hS : S.Finite := h2s_tor
  let M : ℕ := hS.toFinset.sup id + 1
  let t' : ProdZ := fun m => if m < M then 0 else (2 • s) m
  have ht'_diff : ∀ m, M ≤ m → t' m = (2 • s) m := by
    intro m hm
    simp [t', show ¬ m < M by omega]
  have ht'_tor : isTorsion t' := by
    rcases hs with ⟨ks, hks⟩
    refine ⟨ks + 1, ?_⟩
    ext m
    simp only [Pi.smul_apply, Pi.zero_apply]
    by_cases hm : m < M
    · simp [t', hm]
    · rw [ht'_diff m (by omega)]
      have hsm := congrArg (fun f : ProdZ => f m) hks
      simp only [Pi.smul_apply, Pi.zero_apply] at hsm
      have hpow : (2 ^ (ks + 1)) • (2 • s) m = 2 • (2 • ((2 ^ ks) • s m)) := by
        have hk1 : (2 : ℕ) ^ (ks + 1) = 2 * 2 ^ ks := pow_succ' 2 ks
        rw [hk1, mul_smul]
        simp only [Pi.smul_apply]
        rw [smul_comm (2 ^ ks) 2 (s m)]
      rw [hpow, hsm, smul_zero, smul_zero]
  let T' : T := ⟨t', ht'_tor⟩
  have hT'_eq : piD T' = 2 • piD ⟨s, hs⟩ := by
    rw [← map_nsmul]
    change QuotientAddGroup.mk T' = QuotientAddGroup.mk (2 • ⟨s, hs⟩)
    rw [QuotientAddGroup.eq]
    refine (Set.finite_lt_nat M).subset ?_
    intro m hm
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      AddSubmonoidClass.coe_nsmul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, ne_eq] at hm
    by_contra hlt
    exact hm (by simp [T', ht'_diff m (Nat.le_of_not_lt hlt)])
  let g' : G := ⟨(T', piD ⟨s, hs⟩), (mem_G_iff _).mpr hT'_eq⟩
  refine ⟨g', ?_⟩
  ext1
  ext1
  · change (2 ^ n) • T' = t
    rw [ht]
    ext m
    change (2 ^ n) • t' m = 0
    by_cases hm : m < M
    · simp [t', hm]
    · rw [ht'_diff m (by omega)]
      by_contra hne
      have hmS : m ∈ hS.toFinset := hS.mem_toFinset.mpr hne
      have hle : m ≤ hS.toFinset.sup id := Finset.le_sup (f := id) hmS
      omega
  · change (2 ^ n) • piD ⟨s, hs⟩ = d
    exact hd'

private lemma omegaSub_le_V_sub : omegaSub 2 G ≤ V_sub := by
  intro ⟨⟨t, d⟩, htd⟩ hg
  rw [omegaSub, AddSubgroup.mem_iInf] at hg
  change t = 0
  ext m
  obtain ⟨⟨⟨t', d'⟩, _⟩, hpow⟩ := hg (m + 1)
  have ht' : (2 ^ (m + 1)) • t' = t := congrArg (fun p : G => p.1.1) hpow
  have hm := congrArg (fun f : T => f.1 m) ht'
  simp only [AddSubmonoidClass.coe_nsmul, Pi.smul_apply, nsmul_eq_mul] at hm
  rw [ZMod.natCast_self, zero_mul] at hm
  exact hm.symm

private lemma omegaSub_eq_V_sub : omegaSub 2 G = V_sub :=
  le_antisymm omegaSub_le_V_sub V_sub_le_omegaSub

private lemma G_isReduced : IsReduced G := by
  intro H hdiv
  have hle : H ≤ omegaSub 2 G := by
    rw [omegaSub, le_iInf_iff]
    intro n x hx
    obtain ⟨y, _, hy⟩ := hdiv (2 ^ n) (pow_pos two_pos n) x hx
    exact ⟨y, hy⟩
  rw [omegaSub_eq_V_sub] at hle
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, hyH, hy⟩ := hdiv 2 (by norm_num) x hx
  have hy0 : (2 : ℕ) • y = 0 := two_smul_V_sub y (hle hyH)
  rw [← hy, hy0]
  exact zero_mem _

private lemma G_quot_pow1_countable : Countable (G ⧸ powSub 2 G 1) := by
  have hsurj : ∀ b : B, ∃ d : D, (2 : ℕ) • d = piD b.1 := by
    intro b
    simpa using T_div_B_divisible 1 (piD b.1)
  let liftB : B → G := fun b =>
    ⟨(b.1, (hsurj b).choose), (mem_G_iff _).mpr (hsurj b).choose_spec.symm⟩
  let φ : B → G ⧸ powSub 2 G 1 := fun b => QuotientAddGroup.mk (liftB b)
  refine Function.Surjective.countable (f := φ) ?_
  intro q
  obtain ⟨⟨⟨t, d⟩, htd⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨t₁, b, ht⟩ := T_split_pow 1 t
  obtain ⟨d₁, hd₁⟩ := T_div_B_divisible 1 (piD t₁)
  simp only [pow_one] at ht hd₁
  let g₁ : G := ⟨(t₁, d₁), (mem_G_iff _).mpr hd₁.symm⟩
  let rem : G := ⟨(t, d), htd⟩ - 2 • g₁ - liftB b
  have hremV : rem ∈ V_sub := by
    change t - 2 • t₁ - b.1 = 0
    rw [ht]
    abel
  have hrem1 : rem ∈ powSub 2 G 1 := V_sub_le_omegaSub hremV |> fun h =>
    (AddSubgroup.mem_iInf.mp h) 1
  have h2g₁ : 2 • g₁ ∈ powSub 2 G 1 := ⟨g₁, by simp⟩
  have hdiff : ⟨(t, d), htd⟩ - liftB b ∈ powSub 2 G 1 := by
    have : ⟨(t, d), htd⟩ - liftB b = rem + 2 • g₁ := by
      simp [rem]; abel
    rw [this]
    exact AddSubgroup.add_mem _ hrem1 h2g₁
  refine ⟨b, ?_⟩
  change QuotientAddGroup.mk (liftB b) = QuotientAddGroup.mk ⟨(t, d), htd⟩
  rw [QuotientAddGroup.eq, neg_add_eq_sub]
  exact hdiff

private lemma rank_le_aleph0_of_countable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Countable K] [Countable M] : Module.rank K M ≤ ℵ₀ := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := K) (M := M)
  rw [← b.mk_eq_rank'']
  have : Countable ι := b.injective.countable
  exact Cardinal.mk_le_aleph0

private lemma G_ulmFin_le (n : ℕ) : ulmFin 2 G n ≤ ℵ₀ := by
  have : Countable (G ⧸ powSub 2 G 1) := G_quot_pow1_countable
  -- Surject `G ⧸ powSub 2 G 1` onto `powSub 2 G n ⧸ (powSub 2 G (n + 1)).addSubgroupOf (powSub 2 G n)`
  let f : G →+ ↥(powSub 2 G n) :=
    (nsmulAddMonoidHom (α := G) (2 ^ n)).codRestrict (powSub 2 G n) (fun x => ⟨x, rfl⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let q_map : G →+ ↥(powSub 2 G n) ⧸ (powSub 2 G (n + 1)).addSubgroupOf (powSub 2 G n) :=
    (QuotientAddGroup.mk' _).comp f
  have hq_surj : Function.Surjective q_map :=
    (QuotientAddGroup.mk'_surjective _).comp hf_surj
  have hker : powSub 2 G 1 ≤ q_map.ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨x, ?_⟩
    change (2 ^ (n + 1)) • x = (2 ^ n) • ((2 ^ 1) • x)
    rw [← mul_smul, ← pow_add]
  let desc : G ⧸ powSub 2 G 1 → ↥(powSub 2 G n) ⧸
      (powSub 2 G (n + 1)).addSubgroupOf (powSub 2 G n) :=
    QuotientAddGroup.lift (powSub 2 G 1) q_map hker
  have hdesc_surj : Function.Surjective desc := by
    intro y
    obtain ⟨x, rfl⟩ := hq_surj y
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have : Countable (↥(powSub 2 G n) ⧸ (powSub 2 G (n + 1)).addSubgroupOf (powSub 2 G n)) :=
    hdesc_surj.countable
  -- Inject `Layer 2 G (powSub 2 G n) (powSub 2 G (n + 1))` into the above quotient
  let incl : ↥(socle 2 G ⊓ powSub 2 G n) →+
      ↥(powSub 2 G n) ⧸ (powSub 2 G (n + 1)).addSubgroupOf (powSub 2 G n) :=
    (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion inf_le_right)
  have hker2 : (socle 2 G ⊓ powSub 2 G (n + 1)).addSubgroupOf (socle 2 G ⊓ powSub 2 G n) ≤ incl.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    exact hx.2
  let layer_map : Layer 2 G (powSub 2 G n) (powSub 2 G (n + 1)) →+
      ↥(powSub 2 G n) ⧸ (powSub 2 G (n + 1)).addSubgroupOf (powSub 2 G n) :=
    QuotientAddGroup.lift _ incl hker2
  have hlayer_inj : Function.Injective layer_map := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change incl x = 0 at hq
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hq
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨x.2.1, hq⟩
  have : Countable (Layer 2 G (powSub 2 G n) (powSub 2 G (n + 1))) := hlayer_inj.countable
  have : Countable (ModN (Layer 2 G (powSub 2 G n) (powSub 2 G (n + 1))) 2) :=
    (QuotientAddGroup.mk_surjective).countable
  exact rank_le_aleph0_of_countable

private lemma countable_of_rank_le_aleph0 {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Countable K] (hr : Module.rank K M ≤ ℵ₀) : Countable M := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := K) (M := M)
  have hι : #ι ≤ ℵ₀ := by
    simpa [b.mk_eq_rank''] using hr
  have : Countable ι := Cardinal.mk_le_aleph0_iff.mp hι
  exact b.repr.injective.countable

private lemma G_ulmOmega_gt : ¬ ulmOmega 2 G ≤ ℵ₀ := by
  intro hr
  have : Countable (ModN (Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G)) 2) :=
    countable_of_rank_le_aleph0 hr
  -- Show `Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G)` is countable (since `2 • Layer = 0`, `ModN` is equiv to `Layer`)
  -- Actually `omegaSuccSub 2 G = ⊥` and `socle 2 G ⊓ omegaSub 2 G = V_sub`
  have hsucc : omegaSuccSub 2 G = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [omegaSub_eq_V_sub] at hx
    exact two_smul_V_sub x hx
  have htop : socle 2 G ⊓ omegaSub 2 G = V_sub := by
    rw [omegaSub_eq_V_sub, inf_eq_right]
    intro x hx
    exact two_smul_V_sub x hx
  -- Every element of `Layer` has order dividing 2, so `2 • x = 0`, so `ModN` quotient kernel is `⊥`!
  have hlayer_tor : ∀ x : Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G), (2 : ℕ) • x = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk ((2 : ℕ) • x) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    have hxV : x.1 ∈ V_sub := (htop ▸ x.2)
    have h2x : (2 : ℕ) • x.1 = 0 := two_smul_V_sub x.1 hxV
    have hzero : (2 : ℕ) • x = 0 := Subtype.ext (by change (2 : ℕ) • x.1 = 0; exact h2x)
    rw [hzero]
    exact zero_mem _
  -- Hence `ModN.mkQ 2` is injective, so `L` is countable
  let L := Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G)
  have hL_inj : Function.Injective (ModN.mkQ 2 : L →+ ModN L 2) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change QuotientAddGroup.mk x = (0 : L ⧸ (LinearMap.range (LinearMap.lsmul ℤ L 2)).toAddSubgroup) at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx
    rcases hx with ⟨y, hy⟩
    have hy0 : (2 : ℤ) • y = 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
      exact hlayer_tor y
    rw [← hy]
    exact hy0
  have : Countable L := hL_inj.countable
  -- Inject `V_sub` into `L`
  let vToL : V_sub →+ L :=
    (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion (by rw [htop]))
  have hvToL_inj : Function.Injective vToL := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    change QuotientAddGroup.mk (⟨x, htop.symm ▸ hx⟩ : ↥(socle 2 G ⊓ omegaSub 2 G)) = 0 at h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have hxbot : x ∈ (⊥ : AddSubgroup G) := hsucc ▸ h0.2
    exact Subtype.ext hxbot
  have : Countable V_sub := hvToL_inj.countable
  -- Now inject `(ℕ → Bool)` into `V_sub × B`
  let ts : (ℕ → Bool) → T := fun s =>
    ⟨fun m => if s m then (2 ^ m : ℕ) else 0,
     ⟨1, by
       ext m
       simp only [Pi.smul_apply, Pi.zero_apply, pow_one, nsmul_eq_mul]
       split_ifs
       · rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
       · simp⟩⟩
  have hts_inj : Function.Injective ts := by
    intro s₁ s₂ hs
    ext m
    have hm := congrArg (fun t : T => t.1 m) hs
    dsimp [ts] at hm
    have hpow_ne : ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) ≠ 0 := by
      have hval : (((2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))).val = 2 ^ m := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))]
      intro h0
      rw [h0, ZMod.val_zero] at hval
      exact absurd hval.symm (pow_ne_zero m two_ne_zero)
    cases h1 : s₁ m <;> cases h2 : s₂ m <;> simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hm ⊢
    · exact absurd hm.symm hpow_ne
    · exact absurd hm hpow_ne
  let psi : (ℕ → Bool) → V_sub := fun s =>
    ⟨⟨((0 : T), piD (ts s)),
      (mem_G_iff _).mpr (by
        rw [map_zero, eq_comm, ← map_nsmul]
        have h2ts : (2 : ℕ) • ts s = 0 := by
          ext m
          simp only [AddSubmonoidClass.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_zero,
            Pi.zero_apply, nsmul_eq_mul, ts]
          split_ifs
          · rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
          · simp
        rw [h2ts, map_zero])⟩,
     rfl⟩
  let rep : Set.range psi → (ℕ → Bool) := fun y => y.2.choose
  let kappa : (ℕ → Bool) → V_sub × B := fun s =>
    let s0 := rep ⟨psi s, ⟨s, rfl⟩⟩
    have hdiff : ts s - ts s0 ∈ B := by
      have hpsi : psi s = psi s0 := (⟨s, rfl⟩ : psi s ∈ Set.range psi).choose_spec.symm
      have hp : piD (ts s) = piD (ts s0) := congrArg (fun v : V_sub => v.1.1.2) hpsi
      rw [← QuotientAddGroup.eq_zero_iff]
      change piD (ts s - ts s0) = 0
      rw [map_sub, hp, sub_self]
    (psi s, ⟨ts s - ts s0, hdiff⟩)
  have hkappa_inj : Function.Injective kappa := by
    intro s₁ s₂ h12
    have hpsi : psi s₁ = psi s₂ := (Prod.ext_iff.mp h12).1
    have hb : (kappa s₁).2 = (kappa s₂).2 := (Prod.ext_iff.mp h12).2
    have hs0 : rep ⟨psi s₁, ⟨s₁, rfl⟩⟩ = rep ⟨psi s₂, ⟨s₂, rfl⟩⟩ :=
      congrArg rep (Subtype.ext hpsi)
    have ht : ts s₁ - ts (rep ⟨psi s₁, ⟨s₁, rfl⟩⟩) = ts s₂ - ts (rep ⟨psi s₂, ⟨s₂, rfl⟩⟩) :=
      congrArg (fun b : B => b.1) hb
    rw [hs0] at ht
    exact hts_inj (sub_left_injective ht)
  have : Countable (ℕ → Bool) := hkappa_inj.countable
  have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hlt : ℵ₀ < #(ℕ → Bool) := by
    rw [mk_pi]
    simp [prod_const]
    exact cantor ℵ₀
  exact not_le_of_gt hlt hle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459918.main) := by
  intro hmain
  exact G_ulmOmega_gt (hmain 2 G G_isPrimary G_isReduced G_ulmFin_le)
