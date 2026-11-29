import OMAReductions.R_oeis_a087243_R1
import Mathlib

/-! Finite range of A087243: for every even `n ≤ 1000` a prime `p > n` with `p - n` prime.
The witnesses are packed ten bits each into one numeral, indexed by `k = n / 2`; the kernel
extracts `p` and runs the trial-division test, and `pr_sound` turns it into `Nat.Prime`. -/

/-- The witness table: ten bits of `W` per `k`, starting at `k = 1`. -/
private def W : ℕ := 139865453185934382353722521687757192340450965535795201846047351690725243726934044472910355712162705030367070321907851547166055999342751052788780934342019340665286997032612626362572776099913459275393403277409401895261041873146006242054976730374926360188446720607514831666978245161534544645139591251091696981611428459136276781397416929658756960164256053184480555546084528216622459087496687187460604608315162991687860818709548389727467752683532352360985500266760224655759913847679701067061036796359472958863109415172715400453562700698013925614836234981269960526599547740587439157943557007680606749200712303317986132620329440467030528690046358928126216583440900939559291112198585857634537528009876988070243014564669975374120913594390336257198154366735319542440266904994433385138143877130626162299351872457659681851955453555007167701213791332197018105665209629124129845316949978263246015631565073609607997627473803051817797321112036151461617246517919945952788473236907067793697484568723436052454821019557941912762204450567199349976115275248857359265625426348622635758350764646652036178558759234572539302207835135250492692999221712143700890801971252715445567583788492949694256137619981020727590317097592498990158012764846923538073500604371255200694340492306087543550559475082515545086074006849669511886584383064880946352678501422273691631875102921234654311223166373094528920095736273465250931171235630064779723155763412536419157921467984989134500386782196796775932982954843355997336161345203607925655197520501765

private def w (k : ℕ) : ℕ := W >>> (10 * (k - 1)) &&& 1023

private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

private def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n n 2

private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

private theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 n 2 h.2 (fun m hm hlt => by omega)

set_option maxHeartbeats 8000000 in
private theorem charac (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 500) :
    2 * k < w k ∧ pr (w k) = true ∧ pr (w k - 2 * k) = true := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a087243_R1.H1 := by
  intro n h1 he hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by obtain ⟨r, hr⟩ := he; omega⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 500 := by omega
  clear h1 he hn
  obtain ⟨hlt, hp, hq⟩ := charac k hk1 hk2
  exact ⟨w k, pr_sound hp, hlt, pr_sound hq⟩
