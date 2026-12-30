import LJ.Num.FixSound
import LJCheck.Model
import LJ.Certificate

/-! Meaning of the constants, nodes, spectral points and coefficient data of `LJCheck/Model.lean`. -/

open Complex
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b b_pos b_sq h B Pcoeff Node X residues u v complexU complexV)

lemma b_eq : b = Real.sqrt 3 / 2 := rfl

lemma mem_thetaR : thetaR.Mem h := by
  have := RB.mem_ofFrac 2 (q := 5) (by norm_num)
  simpa [thetaR, h] using this

lemma mem_BcR : BcR.Mem B := by
  have := RB.mem_ofFrac 4 (q := 3) (by norm_num)
  simpa [BcR, B] using this

lemma mem_halfR : halfR.Mem (1 / 2) := by
  have := RB.mem_ofFrac 1 (q := 2) (by norm_num)
  simpa [halfR] using this

lemma mem_bR : bR.Mem b := by
  have := RB.mem_divNat (k := 2) (by norm_num) mem_sqrt3R
  simpa [bR, b] using this

lemma bR_pos : bR.pos = true := by decide

lemma mem_kappaR : kappaR.Mem LJ.kappa := by
  have := RB.mem_mul mem_piR (RB.mem_inv mem_bR bR_pos)
  unfold LJ.kappa
  rw [div_eq_mul_inv]
  exact this

lemma mem_absB {a : RB} {x : ℝ} (ha : a.Mem x) : (absB a).Mem |x| := by
  unfold RB.Mem absB at *
  dsimp only
  have e : ((a.mid.natAbs : ℤ) : ℝ) = |(a.mid : ℝ)| := by
    rw [Int.cast_natCast, RB.abs_natAbs_cast]
  rw [e]
  have h1 := abs_abs_sub_abs_le_abs_sub (x * 2 ^ 80) (a.mid : ℝ)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at h1
  exact h1.trans ha

/-! ### Trigonometric table -/

lemma exp_omega (k : ℕ) (hk : k < 12) :
    Complex.exp (I * π * k / 6) =
      (OAI.SharpPlanar.cosTable k : ℂ) + (OAI.SharpPlanar.sinTable k : ℂ) * I := by
  have h := OAI.SharpPlanar.trig_table k (by omega)
  have e : I * π * k / 6 = ((π * k / 6 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h.1, h.2]

lemma exp_omega_mod (k : ℕ) :
    Complex.exp (I * π * k / 6) = Complex.exp (I * π * (k % 12 : ℕ) / 6) := by
  have e : I * π * k / 6 = I * π * (k % 12 : ℕ) / 6 + (k / 12 : ℕ) * (2 * π * I) := by
    have h : (k : ℂ) = (k % 12 : ℕ) + 12 * (k / 12 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div k 12).symm
    conv_lhs => rw [h]
    ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma mem_omega (k : ℕ) : (omega k).Mem (Complex.exp (I * π * k / 6)) := by
  rw [exp_omega_mod k, exp_omega _ (Nat.mod_lt _ (by norm_num))]
  have ho : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  have hz : RB.zero.Mem 0 := RB.mem_zero
  have hb := mem_bR
  have hh := mem_halfR
  unfold omega
  have hlt : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = m at hlt ⊢
  have key : ∀ {a c : RB} {x y x' y' : ℝ}, a.Mem x → c.Mem y → x' = x → y' = y →
      (CB.mk2 a c).Mem ((x' : ℂ) + (y' : ℂ) * I) := by
    intro a c x y x' y' ha hc h1 h2; rw [h1, h2]; exact CB.mem_mk2 ha hc
  interval_cases m <;>
    simp only [OAI.SharpPlanar.cosTable, OAI.SharpPlanar.sinTable]
  · exact key ho hz rfl rfl
  · exact key hb hh rfl rfl
  · exact key hh hb rfl rfl
  · exact key hz ho rfl rfl
  · exact key (RB.mem_neg hh) hb (by ring) rfl
  · exact key (RB.mem_neg hb) hh rfl rfl
  · exact key (RB.mem_neg ho) hz (by ring) rfl
  · exact key (RB.mem_neg hb) (RB.mem_neg hh) rfl (by ring)
  · exact key (RB.mem_neg hh) (RB.mem_neg hb) (by ring) rfl
  · exact key hz (RB.mem_neg ho) rfl (by ring)
  · exact key hh (RB.mem_neg hb) rfl rfl
  · exact key hb (RB.mem_neg hh) rfl (by ring)

lemma mem_PcC (l : ℕ) : (PcC l).Mem (Pcoeff l) := by
  have hb := mem_bR
  have hn : ∀ n : ℤ, (RB.ofInt n).Mem n := RB.mem_ofInt
  have h2b : (bR.mulInt 2).Mem (2 * b) := by simpa using RB.mem_mulInt 2 hb
  have hm2b : (bR.mulInt (-2)).Mem (-2 * b) := by simpa using RB.mem_mulInt (-2) hb
  have hr : ∀ {a : RB} {x : ℝ} {z : ℂ}, a.Mem x → z = x → (CB.ofRB a).Mem z := by
    intro a x z ha hz; rw [hz]; exact CB.mem_ofRB ha
  have key : ∀ {a c : RB} {x y : ℝ} {z : ℂ}, a.Mem x → c.Mem y → z = x + y * I →
      (CB.mk2 a c).Mem z := by
    intro a c x y z ha hc hz; rw [hz]; exact CB.mem_mk2 ha hc
  match l with
  | 0 => exact hr (hn 5) (by simp [Pcoeff])
  | 1 => exact key (hn (-1)) h2b (by simp [Pcoeff]; ring)
  | 2 => exact key (hn 1) h2b (by simp [Pcoeff]; ring)
  | 3 => exact hr (hn (-2)) (by simp [Pcoeff])
  | 4 => exact key (RB.mem_neg mem_halfR) hb (by simp [Pcoeff]; ring)
  | 5 => exact key (hn (-1)) hm2b (by simp [Pcoeff]; ring)
  | 6 => exact hr (hn 1) (by simp [Pcoeff])
  | (n + 7) => simpa [PcC, Pcoeff] using CB.mem_zero

/-- `P_0, 2P_1, …, 2P_6`. -/
noncomputable def Pp (l : ℕ) : ℂ := if l = 0 then Pcoeff 0 else 2 * Pcoeff l

lemma mem_PcP (l : ℕ) : (PcP l).Mem (Pp l) := by
  unfold PcP Pp
  split
  · exact mem_PcC 0
  · have := CB.mem_mulInt 2 (mem_PcC l)
    simpa using this

noncomputable def Aex (j r : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (6 - j),
    ((((j + 1 + i : ℕ) : ℝ) / 6 : ℝ) : ℂ) *
      (Pcoeff (j + 1 + i) * Complex.exp (I * π * ((j + 1 + i) * r : ℕ) / 6))

noncomputable def Bex (j r : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (6 - j),
    Pcoeff (j + 1 + i) * Complex.exp (I * π * ((j + 1 + i) * r : ℕ) / 6)

lemma mem_Acoef (j r : ℕ) : (Acoef j r).Mem (Aex j r) := by
  refine mem_sumCB fun i _ => ?_
  have h1 := CB.mem_mul (mem_PcC (j + 1 + i)) (mem_omega ((j + 1 + i) * r))
  have h2 : (RB.ofFrac ((j + 1 + i : ℕ) : ℤ) 6).Mem (((j + 1 + i : ℕ) : ℝ) / 6) := by
    have := RB.mem_ofFrac ((j + 1 + i : ℕ) : ℤ) (q := 6) (by norm_num)
    simpa using this
  exact CB.mem_mulRB h2 h1

lemma mem_Bcoef (j r : ℕ) : (Bcoef j r).Mem (Bex j r) := by
  refine mem_sumCB fun i _ => ?_
  exact CB.mem_mul (mem_PcC (j + 1 + i)) (mem_omega ((j + 1 + i) * r))

lemma phase_residue (n l : ℕ) :
    Complex.exp (I * π * (l : ℂ) / 6 * n) = Complex.exp (I * π * (l * (n % 12) : ℕ) / 6) := by
  have e : I * π * (l : ℂ) / 6 * n =
      I * π * (l * (n % 12) : ℕ) / 6 + (l * (n / 12) : ℕ) * (2 * π * I) := by
    have h : (n : ℂ) = (n % 12 : ℕ) + 12 * (n / 12 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div n 12).symm
    conv_lhs => rw [h]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma sum_Icc_shift (j : ℕ) (hj : j < 6) (f : ℕ → ℂ) :
    ∑ l ∈ Finset.Icc (j + 1) 6, f l = ∑ i ∈ Finset.range (6 - j), f (j + 1 + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  congr 2
  omega

/-- `u(n,j,t)` through the residue tables. -/
lemma complexU_eq (n j : ℕ) (hj : j < 6) (t : ℂ) :
    complexU n j t = -2 * (π : ℂ) ^ 2 * Complex.exp (-I * π * t * n) *
      (Aex j (n % 12) - t * Bex j (n % 12)) := by
  unfold complexU Aex Bex
  rw [sum_Icc_shift j hj]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phase_residue n (j + 1 + i)]
  push_cast
  ring

lemma complexV_eq (n j : ℕ) (hj : j < 6) (t : ℂ) :
    complexV n j t = 2 * I * π * Complex.exp (-I * π * t * n) * Bex j (n % 12) := by
  unfold complexV Bex
  rw [sum_Icc_shift j hj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phase_residue n (j + 1 + i)]

/-! ### Nodes -/

lemma nodeNat_isNode (k : ℕ) : 0 < nodeNat k ∧ nodeNat k % 12 ∈ residues := by
  have h : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  unfold nodeNat
  generalize k % 6 = r at h
  interval_cases r <;> refine ⟨by simp only [resNat]; omega, ?_⟩ <;>
    simp [resNat, residues, Nat.add_mod]

/-- The `k`-th positive node. -/
def node (k : ℕ) : Node := ⟨nodeNat k, nodeNat_isNode k⟩

lemma nodeNat_mono : StrictMono nodeNat := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := Nat.div_add_mod k 6
  have h2 := Nat.mod_lt k (show 0 < 6 by norm_num)
  have h3 : (k + 1) / 6 = k / 6 + (if k % 6 = 5 then 1 else 0) := by split <;> omega
  have h4 : (k + 1) % 6 = if k % 6 = 5 then 0 else k % 6 + 1 := by split <;> omega
  unfold nodeNat
  rw [h3, h4]
  generalize k % 6 = r at h2
  generalize k / 6 = q
  interval_cases r <;> simp [resNat] <;> omega

lemma nodeNat_inj : Function.Injective nodeNat := nodeNat_mono.injective

lemma nodeNat_le_iff (k : ℕ) : nodeNat k ≤ 276 ↔ k < 138 := by
  have h137 : nodeNat 137 = 276 := by decide
  have h138 : nodeNat 138 = 277 := by decide
  constructor
  · intro h
    by_contra hk
    have := nodeNat_mono.monotone (show 138 ≤ k by omega)
    omega
  · intro hk
    have := nodeNat_mono.monotone (show k ≤ 137 by omega)
    omega

lemma exists_nodeNat {n : ℕ} (hn : 0 < n) (hr : n % 12 ∈ residues) : ∃ k, nodeNat k = n := by
  have h := Nat.div_add_mod n 12
  simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  · refine ⟨6 * (n / 12 - 1) + 5, ?_⟩
    have h1 : (6 * (n / 12 - 1) + 5) / 6 = n / 12 - 1 := by omega
    have h2 : (6 * (n / 12 - 1) + 5) % 6 = 5 := by omega
    rw [nodeNat, h1, h2]; simp [resNat]; omega
  · refine ⟨6 * (n / 12) + 0, ?_⟩
    have h1 : (6 * (n / 12) + 0) / 6 = n / 12 := by omega
    have h2 : (6 * (n / 12) + 0) % 6 = 0 := by omega
    rw [nodeNat, h1, h2]; simp [resNat]; omega
  · refine ⟨6 * (n / 12) + 1, ?_⟩
    have h1 : (6 * (n / 12) + 1) / 6 = n / 12 := by omega
    have h2 : (6 * (n / 12) + 1) % 6 = 1 := by omega
    rw [nodeNat, h1, h2]; simp [resNat]; omega
  · refine ⟨6 * (n / 12) + 2, ?_⟩
    have h1 : (6 * (n / 12) + 2) / 6 = n / 12 := by omega
    have h2 : (6 * (n / 12) + 2) % 6 = 2 := by omega
    rw [nodeNat, h1, h2]; simp [resNat]; omega
  · refine ⟨6 * (n / 12) + 3, ?_⟩
    have h1 : (6 * (n / 12) + 3) / 6 = n / 12 := by omega
    have h2 : (6 * (n / 12) + 3) % 6 = 3 := by omega
    rw [nodeNat, h1, h2]; simp [resNat]; omega
  · refine ⟨6 * (n / 12) + 4, ?_⟩
    have h1 : (6 * (n / 12) + 4) / 6 = n / 12 := by omega
    have h2 : (6 * (n / 12) + 4) % 6 = 4 := by omega
    rw [nodeNat, h1, h2]; simp [resNat]; omega

lemma n0Nat_le (k : ℕ) (hk : k < 139) : n0Nat k ≤ 276 := by
  unfold n0Nat
  split
  · omega
  · exact (nodeNat_le_iff _).mpr (by omega)

end LJCheck
