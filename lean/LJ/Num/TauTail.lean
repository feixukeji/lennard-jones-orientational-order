import LJ.Num.TauLin
import LJ.Num.Far

/-! Soundness of the tail check `s ≥ 89.5` (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData positiveData cardinalSeries K P residues densityBound)
open LJ (trunc)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-- The low coefficients at `s ≥ 89.5`; `c 0`, `d 0` are the extra data at the origin. -/
noncomputable def lowS (c d : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range 139, if n0Nat n ≤ 88 then
    |c n| / (179 / 2 - n0Nat n) ^ 2 + |d n| / (179 / 2 - n0Nat n) else 0

noncomputable def highS (c d : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range 139, if n0Nat n ≤ 88 then 0 else |c n| + |d n|

lemma n0Nat_succ (k : ℕ) : n0Nat (k + 1) = nodeNat k := by simp [n0Nat]

lemma nodeNat_le_88 {k : ℕ} : nodeNat k ≤ 88 ↔ k < 45 := by
  have h44 : nodeNat 44 = 88 := by decide
  constructor
  · intro h
    by_contra hc
    have := nodeNat_mono.monotone (show 45 ≤ k by omega)
    have h45 : nodeNat 45 = 91 := by decide
    omega
  · intro h
    have := nodeNat_mono.monotone (show k ≤ 44 by omega)
    omega

lemma lowS_eq (c d : ℕ → ℝ) : lowS c d = |c 0| / (179 / 2) ^ 2 + |d 0| / (179 / 2) +
    ∑ k ∈ Finset.range 45, (|c (k + 1)| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
      |d (k + 1)| / (179 / 2 - (nodeNat k : ℝ))) := by
  unfold lowS
  rw [Finset.sum_range_succ' _ 138, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h00 : n0Nat 0 = 0 := rfl
    rw [h00, if_pos (by norm_num : (0 : ℕ) ≤ 88), Nat.cast_zero, sub_zero]
  · have e : ∀ k ∈ Finset.range 138, (if n0Nat (k + 1) ≤ 88 then
          |c (k + 1)| / (179 / 2 - (n0Nat (k + 1) : ℝ)) ^ 2 +
            |d (k + 1)| / (179 / 2 - (n0Nat (k + 1) : ℝ)) else 0) =
        if k ∈ Finset.range 45 then |c (k + 1)| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
            |d (k + 1)| / (179 / 2 - (nodeNat k : ℝ)) else 0 := by
      intro k _
      rw [n0Nat_succ]
      by_cases h : k < 45
      · rw [if_pos (nodeNat_le_88.mpr h), if_pos (Finset.mem_range.mpr h)]
      · rw [if_neg (fun hc => h (nodeNat_le_88.mp hc)), if_neg (fun hc => h (Finset.mem_range.mp hc))]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_mem]
    congr 1

/-- The bracket of the low part. -/
lemma low_sum_le {p : CardinalData} {c d : ℕ → ℝ} {η : ℝ} (h0 : p.c₀ = c 0) (h1 : p.d₀ = d 0)
    (hx : ‖p.x - xrefR c d‖ ≤ η) {s : ℝ} (hs : 179 / 2 ≤ s) :
    |p.c₀ / s ^ 2 + p.d₀ / s + ∑' n : Node, ((lowData p).x (n, false) / (s - n.val) ^ 2 +
      (lowData p).x (n, true) / (s - n.val))| ≤ lowS c d + η := by
  set f : Node → ℝ := fun n => (lowData p).x (n, false) / (s - n.val) ^ 2 +
    (lowData p).x (n, true) / (s - n.val) with hf
  have hη : 0 ≤ η := (norm_nonneg _).trans hx
  have hzero : ∀ n : Node, 88 < n.val → f n = 0 := by
    intro n hn
    have hz : ∀ i : Bool, (lowData p).x (n, i) = 0 := by
      intro i
      change LJ.truncFun 88 p.x (n, i) = 0
      unfold LJ.truncFun
      rw [if_neg (by simp; omega)]
    rw [hf]; dsimp only; rw [hz, hz]; simp
  have htsum : (∑' n : Node, f n) = ∑ k ∈ Finset.range 45, f (node k) := by
    rw [← Finset.sum_image (fun a _ c _ hac => node_injective hac)]
    refine tsum_eq_sum fun n hn => ?_
    by_contra hne
    have hle : n.val ≤ 88 := by
      by_contra hc
      exact hne (hzero n (by omega))
    obtain ⟨k, hk⟩ := exists_nodeNat n.property.1 n.property.2
    exact hn (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (nodeNat_le_88.mp (hk ▸ hle)), Subtype.ext hk⟩)
  have hs0 : 0 < s := by linarith
  have g0 : |p.c₀ / s ^ 2| ≤ |c 0| / (179 / 2) ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hs0 2), h0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hs 2)
  have g1 : |p.d₀ / s| ≤ |d 0| / (179 / 2) := by
    rw [abs_div, abs_of_pos hs0, h1]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hs
  set e : X := p.x - xrefR c d with he
  have hterm : ∀ k ∈ Finset.range 45, |f (node k)| ≤
      (|c (k + 1)| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
        |d (k + 1)| / (179 / 2 - (nodeNat k : ℝ))) +
      (|e (node k, false)| + |e (node k, true)|) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hn := nodeNat_le_88.mpr hk'
    have hnr : (nodeNat k : ℝ) ≤ 88 := by exact_mod_cast hn
    have hnv : (node k).val = nodeNat k := rfl
    have hx0 : ∀ i : Bool, (lowData p).x (node k, i) = p.x (node k, i) := by
      intro i
      change LJ.truncFun 88 p.x (node k, i) = p.x (node k, i)
      unfold LJ.truncFun
      rw [if_pos (by rw [hnv]; exact hn)]
    have hsplitx : ∀ i : Bool, |p.x (node k, i)| ≤
        |if i then d (k + 1) else c (k + 1)| + |e (node k, i)| := by
      intro i
      have h : p.x (node k, i) = (if i then d (k + 1) else c (k + 1)) + e (node k, i) := by
        rw [he, lp.coeFn_sub, Pi.sub_apply, xrefR_apply c d (by omega : k < 138)]; ring
      rw [h]; exact abs_add_le _ _
    have a0 := hsplitx false
    have a1 := hsplitx true
    simp only [Bool.false_eq_true, if_false, if_true] at a0 a1
    have hd : 1 ≤ s - nodeNat k := by linarith
    have hd' : (0 : ℝ) < 179 / 2 - nodeNat k := by linarith
    have hle : 179 / 2 - (nodeNat k : ℝ) ≤ s - nodeNat k := by linarith
    have hsn : (0 : ℝ) < s - nodeNat k := by linarith
    rw [hf]; dsimp only
    rw [hx0, hx0, hnv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (pow_pos hsn 2), abs_of_pos hsn]
    have t0 : |p.x (node k, false)| / (s - nodeNat k) ^ 2 ≤
        |c (k + 1)| / (179 / 2 - nodeNat k) ^ 2 + |e (node k, false)| := by
      refine (div_le_div_of_nonneg_right a0 (pow_pos hsn 2).le).trans ?_
      rw [add_div]
      refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hd' 2)
        (pow_le_pow_left₀ hd'.le hle 2)) ?_
      exact div_le_self (abs_nonneg _) (one_le_pow₀ hd)
    have t1 : |p.x (node k, true)| / (s - nodeNat k) ≤
        |d (k + 1)| / (179 / 2 - nodeNat k) + |e (node k, true)| := by
      refine (div_le_div_of_nonneg_right a1 hsn.le).trans ?_
      rw [add_div]
      refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hd' hle) ?_
      exact div_le_self (abs_nonneg _) hd
    linarith
  have hE : ∑ k ∈ Finset.range 45, (|e (node k, false)| + |e (node k, true)|) ≤ η := by
    refine le_trans ?_ hx
    rw [OAI.SharpPlanar.X_norm e]
    rw [← Finset.sum_image (g := node) (f := fun n => |e (n, false)| + |e (n, true)|)
      (fun a _ c _ hac => node_injective hac)]
    exact (OAI.SharpPlanar.X_summable_pairs e).sum_le_tsum _
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumf : |∑' n : Node, f n| ≤ (∑ k ∈ Finset.range 45,
        (|c (k + 1)| / (179 / 2 - (nodeNat k : ℝ)) ^ 2 +
          |d (k + 1)| / (179 / 2 - (nodeNat k : ℝ)))) + η := by
    rw [htsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl hE
  rw [lowS_eq]
  refine le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add g0 g1)) hsumf)) (le_of_eq ?_)
  ring

lemma norm_high_le {p : CardinalData} {c d : ℕ → ℝ} {η : ℝ} (hx : ‖p.x - xrefR c d‖ ≤ η) :
    ‖p.x - trunc 88 p.x‖ ≤ highS c d + η := by
  have e : p.x - trunc 88 p.x = (xrefR c d - trunc 88 (xrefR c d)) +
      ((p.x - xrefR c d) - trunc 88 (p.x - xrefR c d)) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have e2 : xrefR c d - trunc 88 (xrefR c d) = ∑ k ∈ Finset.range 138,
        if nodeNat k ≤ 88 then 0 else
          (lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, false) (c (k + 1)) +
            lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, true) (d (k + 1))) := by
      unfold xrefR
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_add, trunc_single, trunc_single]
      have hn : (node k).val = nodeNat k := rfl
      simp only [hn]
      by_cases h : nodeNat k ≤ 88
      · rw [if_pos h, if_pos h, if_pos h, sub_self]
      · rw [if_neg h, if_neg h, if_neg h, add_zero, sub_zero]
    rw [e2]
    unfold highS
    rw [Finset.sum_range_succ' _ 138]
    have h00 : n0Nat 0 = 0 := rfl
    rw [h00, if_pos (by norm_num : (0 : ℕ) ≤ 88), add_zero]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [n0Nat_succ]
    split
    · simp
    · refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_single, norm_single]
  · refine le_trans (LJ.norm_le_of_abs_le (p.x - xrefR c d) _ (fun ni => ?_)) hx
    have e2 : ((p.x - xrefR c d) - trunc 88 (p.x - xrefR c d)) ni =
        (p.x - xrefR c d) ni - LJ.truncFun 88 (p.x - xrefR c d) ni := rfl
    rw [e2]
    unfold LJ.truncFun
    split
    · rw [sub_self, abs_zero]; exact abs_nonneg _
    · rw [sub_zero]

set_option maxHeartbeats 1600000 in
/-- The analytic core of the tail argument. -/
theorem tail_core {q0 : Quad} (ok : CtxOk q0) (hP : checkPCore (mkCtx q0) = true)
    {p q : CardinalData} {c d bc bd : ℕ → ℝ} {η : ℝ} (h0 : p.c₀ = c 0) (h1 : p.d₀ = d 0)
    (hp : ‖p.x - xrefR c d‖ ≤ η) (hq0 : q.c₀ = bc 0) (hq1 : q.d₀ = bd 0)
    (hq : ‖q.x - xrefR bc bd‖ ≤ η)
    (hmain : 198 * (highS c d + η) * (π * π) +
      (25 * |q.C| + 198 * (∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η)) *
        (29 / 10) * (1173 / 100 * (1173 / 100)) * Real.exp (-(1877 / 10000 * (179 / 2))) + 1 / 1000 <
      p.C - lowS c d - η)
    {U : ℕ → ℝ → ℝ} (hU : IsJetA U) (hU2 : ∀ s : ℝ, 179 / 2 ≤ s → |2 * U 2 s| ≤ 1 / 1000)
    (hnode : ∀ n : Node, 91 ≤ n.val →
      U 0 n.val + HJ p q 0 n.val = 0 ∧ U 1 n.val + HJ p q 1 n.val = 0)
    {s : ℝ} (hs : 179 / 2 ≤ s) (hne : ∀ n : Node, s ≠ (n.val : ℝ)) :
    0 < U 0 s + HJ p q 0 s := by
  set ζ : ℝ := 198 * (highS c d + η) * (π * π) +
      (25 * |q.C| + 198 * (∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η)) *
        (29 / 10) * (1173 / 100 * (1173 / 100)) * Real.exp (-(1877 / 10000 * (179 / 2))) +
      1 / 1000 with hζ
  obtain ⟨m, h91, hres, habs, hbar⟩ := barrier ok hP hs
  set n : Node := ⟨m, by omega, hres⟩ with hn
  have hsm : s ≠ (m : ℝ) := hne n
  have hm91 : (91 : ℝ) ≤ m := by exact_mod_cast h91
  -- the high part
  set Z : ℕ → ℝ → ℝ := fun k y => U k y + HJ (positiveData (p.x - trunc 88 p.x)) q k y with hZ
  have hZj : IsJetA Z := hU.add (isJetA_HJ _ _)
  have hsplit : ∀ k y, U k y + HJ p q k y =
      cardinalSeries (lowData p) k y / (k.factorial : ℝ) + Z k y := by
    intro k y
    rw [HJ_eq_low p q, hZ]; ring
  have hlow := low_node p n (by change 88 < m; omega)
  have hnv : ((n.val : ℕ) : ℝ) = (m : ℝ) := rfl
  have hnd := hnode n h91
  rw [hnv] at hlow hnd
  have hZ0 : Z 0 m = 0 := by
    have := hsplit 0 (m : ℝ)
    rw [hnd.1, hlow.1, zero_div, zero_add] at this
    exact this.symm
  have hZ1 : Z 1 m = 0 := by
    have := hsplit 1 (m : ℝ)
    rw [hnd.2, hlow.2, zero_div, zero_add] at this
    exact this.symm
  -- the second derivative
  have hqn : ‖q.x‖ ≤ ∑ k ∈ Finset.range 138, (|bc (k + 1)| + |bd (k + 1)|) + η :=
    (norm_le_norm_add_norm_sub' q.x (xrefR bc bd)).trans (add_le_add (norm_xrefR_le bc bd) hq)
  have hV : 25 * |q.C| + densityBound * (|q.c₀| + |q.d₀| + ‖q.x‖) ≤
      25 * |q.C| + 198 * (∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η) := by
    have h2 : 0 ≤ |q.c₀| + |q.d₀| + ‖q.x‖ := by positivity
    have h3 : |q.c₀| + |q.d₀| + ‖q.x‖ ≤ ∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η := by
      rw [Finset.sum_range_succ' _ 138, hq0, hq1]; linarith
    have h4 := mul_le_mul densityBound_le h3 h2 (by norm_num)
    linarith
  have hhigh := norm_high_le hp
  have hW : 25 * |(positiveData (p.x - trunc 88 p.x)).C| +
      densityBound * (|(positiveData (p.x - trunc 88 p.x)).c₀| +
        |(positiveData (p.x - trunc 88 p.x)).d₀| + ‖(positiveData (p.x - trunc 88 p.x)).x‖) ≤
      198 * (highS c d + η) := by
    have e : 25 * |(positiveData (p.x - trunc 88 p.x)).C| +
      densityBound * (|(positiveData (p.x - trunc 88 p.x)).c₀| +
        |(positiveData (p.x - trunc 88 p.x)).d₀| + ‖(positiveData (p.x - trunc 88 p.x)).x‖) =
      densityBound * ‖p.x - trunc 88 p.x‖ := by simp [positiveData]
    rw [e]
    exact mul_le_mul densityBound_le hhigh (norm_nonneg _) (by norm_num)
  have hZ2 : ∀ y : ℝ, 179 / 2 ≤ y → |2 * Z 2 y| ≤ ζ := by
    intro y hy
    have h2 := HJ_abs_le hW hV 2 (t := 179 / 2) (ρ := 1) (by norm_num) hy (by norm_num)
    have h3 := hU2 y hy
    rw [hZ]; dsimp only
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2 (HJ _ _ _ _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [one_pow, mul_one] at h2
    have h5 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h5] at h2
    rw [hζ]
    have e1 : 2 * (198 * (highS c d + η) * ((π * 1) ^ 2 / 2) +
        (25 * |q.C| + 198 * (∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η)) * (29 / 10) *
          ((1173 / 100 * 1) ^ 2 / 2) * Real.exp (-(1877 / 10000 * (179 / 2)))) =
        198 * (highS c d + η) * (π * π) +
          (25 * |q.C| + 198 * (∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η)) *
            (29 / 10) * (1173 / 100 * (1173 / 100)) *
              Real.exp (-(1877 / 10000 * (179 / 2))) := by ring
    linarith
  -- Taylor at the node
  set δ : ℝ := |s - m| with hδ
  have hδ0 : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hsm)
  have hbound : ∀ y ∈ Icc ((m : ℝ) - δ) (m + δ), |Z (1 + 1) y| * δ ^ (1 + 1) ≤ ζ / 2 * δ ^ 2 := by
    intro y hy
    have hy' : 179 / 2 ≤ y := by
      rcases le_total s m with h | h
      · have e : δ = m - s := by rw [hδ, abs_of_nonpos (by linarith)]; ring
        linarith [hy.1]
      · linarith [hy.1]
    have h2 := hZ2 y hy'
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmem : s ∈ Icc ((m : ℝ) - δ) (m + δ) := by
    have := abs_le.mp (le_refl δ)
    exact ⟨by linarith [neg_abs_le (s - m)], by linarith [le_abs_self (s - m)]⟩
  have hlo := jet_lower hZj hδ0 1 (fun _ => 0) (fun k hk => by
    have : k = 0 := by omega
    subst this
    rw [zero_add, hZ1]; simp) hbound hmem
  rw [hZ0] at hlo
  simp only [Finset.sum_const_zero, sub_zero, zero_sub] at hlo
  -- the low part
  have hR := (abs_le.mp (low_sum_le h0 h1 hp hs)).1
  have hfac := low_factor p ⟨#[], #[]⟩ hs
  set Br := p.c₀ / s ^ 2 + p.d₀ / s + ∑' n : Node, ((lowData p).x (n, false) / (s - n.val) ^ 2 +
      (lowData p).x (n, true) / (s - n.val)) with hBr
  have hζ0 : 0 ≤ ζ := (abs_nonneg _).trans (hZ2 s hs)
  have hPs : 0 < P s := lt_of_lt_of_le (by have := sq_pos_of_ne_zero (sub_ne_zero.mpr hsm); linarith) hbar
  have hlowval : cardinalSeries (lowData p) 0 s = P s * (p.C + Br) := by
    rw [hfac, hBr]; ring
  have hsq : δ ^ 2 = (s - m) ^ 2 := by rw [hδ, sq_abs]
  rw [hsplit 0 s, hlowval]
  have h7 : ζ < p.C + Br := by linarith
  have h8 : P s * ζ < P s * (p.C + Br) := mul_lt_mul_of_pos_left h7 hPs
  have h9 := mul_le_mul_of_nonneg_right hbar hζ0
  rw [Nat.factorial_zero, Nat.cast_one, div_one]
  rw [hsq] at hlo
  nlinarith

section row

variable {q0 : Quad} {r : Array (Coef × Coef)} {z : ℝ} (hz : |z| ≤ 1)
  {R : Row} {co : List (ℕ × ℝ)} (hco : CoAt R z co)

include hz hco

lemma mem_combB (lst : ℕ → ListD) (part : ListD → RB) (w : ℕ → ℝ)
    (h : ∀ f < 30, (part (lst f)).Mem (w f)) : (combB lst part R).Mem (combR co w) := by
  unfold combB
  have h1 := foldl_TM (z := z) hco (fun f => part (lst f)) w h (TM.const RB.zero) 0
    (TM.mem_const RB.mem_zero)
  rw [zero_add] at h1
  exact TM.mem_coll hz h1

lemma mem_rowEta : (rowEta R).Mem (4 / 10 ^ 8 + absComb co fun _ => 1 / 10 ^ 9) :=
  foldl_abs hz hco (fun _ => tauDelta) (fun _ => 1 / 10 ^ 9) (fun _ _ => mem_tauDelta) _ _ mem_tauY

/-- Soundness of the tail check for a row. -/
theorem row_tail (ok : CtxOk q0) (hP : checkPCore (mkCtx q0) = true) (h : rowTail r R = true)
    {x : ℕ → X × X} (hx : CloseT r x) {y1 y2 : X} (hy1 : ‖y1‖ ≤ 4 / 10 ^ 8)
    (hy2 : ‖y2‖ ≤ 4 / 10 ^ 8) {U : ℕ → ℝ → ℝ} (hU : IsJetA U)
    (hU2 : ∀ s : ℝ, 179 / 2 ≤ s → |2 * U 2 s| ≤ 1 / 1000)
    (hnode : ∀ n : Node, 91 ≤ n.val → ∀ k < 2,
      U k n.val + combJ x co k n.val + HJ (positiveData y1) (positiveData y2) k n.val = 0)
    {s : ℝ} (hs : 179 / 2 ≤ s) (hne : ∀ n : Node, s ≠ (n.val : ℝ)) :
    0 < U 0 s + combJ x co 0 s + HJ (positiveData y1) (positiveData y2) 0 s := by
  have hlt := coAt_lt hco
  set η : ℝ := 4 / 10 ^ 8 + absComb co fun _ => 1 / 10 ^ 9 with hη
  set c : ℕ → ℝ := fun k => combR co fun f => cR (fundP (refX r) f) k (lstP r f).co with hc
  set d : ℕ → ℝ := fun k => combR co fun f => dR' (fundP (refX r) f) k (lstP r f).co with hd
  set bc : ℕ → ℝ := fun k => combR co fun f => cR (fundQ (refX r) f) k (lstQ r f).co with hbc
  set bd : ℕ → ℝ := fun k => combR co fun f => dR' (fundQ (refX r) f) k (lstQ r f).co with hbd
  have key : ∀ (p : ℕ → CardinalData) (L : ℕ → ListD) (pr : ℕ → CardinalData) (y : X),
      (∀ f, Rep (L f) (pr f)) → (∀ f < 30, ‖(p f).x - xref (L f).co‖ ≤ 1 / 10 ^ 9) →
      ‖y‖ ≤ 4 / 10 ^ 8 →
      ‖(combD p y co).x - xrefR (fun k => combR co fun f => cR (pr f) k (L f).co)
        (fun k => combR co fun f => dR' (pr f) k (L f).co)‖ ≤ η := by
    intro p L pr y _ hcl hy
    rw [← combX_xref co (fun f k => cR (pr f) k (L f).co) (fun f k => dR' (pr f) k (L f).co)]
    have e : ∀ f, xrefR (fun k => cR (pr f) k (L f).co) (fun k => dR' (pr f) k (L f).co) =
        xref (L f).co := by
      intro f
      rw [xref_eq]
      unfold xrefR
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [cR, dR']
    have e2 : (combD p y co).x - combX co (fun f => xrefR (fun k => cR (pr f) k (L f).co)
        (fun k => dR' (pr f) k (L f).co)) =
        (combX co (fun f => (p f).x) - combX co (fun f => xref (L f).co)) + y := by
      simp only [e, combD]; abel
    rw [e2, hη, add_comm (4 / 10 ^ 8 : ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (combX_sub_norm_le hlt _ _ _ hcl) hy)
  have hp := key (fundP x) (lstP r) (fundP (refX r)) y1 (repP r) (fun f hf => closeP hx hf) hy1
  have hq := key (fundQ x) (lstQ r) (fundQ (refX r)) y2 (repQ r) (fun f hf => closeQ hx hf) hy2
  have dt := fun f => fund_sub_data x r f
  -- the numeric condition
  have mP : ∀ f < 30, aget (memo 30 (lstP r)) f = lstP r f := fun f hf => aget_memo _ hf
  have mQ : ∀ f < 30, aget (memo 30 (lstQ r)) f = lstQ r f := fun f hf => aget_memo _ hf
  have hac : ∀ k < 139, (aget (memo 139 fun k => absB (combB (aget (memo 30 (lstP r)))
      (fun L => coefC L k) R)) k).Mem |c k| := by
    intro k hk
    rw [aget_memo _ hk]
    exact mem_absB (mem_combB hz hco _ _ _ fun f hf => by rw [mP f hf]; exact mem_coefC (repP r f) k)
  have had : ∀ k < 139, (aget (memo 139 fun k => absB (combB (aget (memo 30 (lstP r)))
      (fun L => coefD L k) R)) k).Mem |d k| := by
    intro k hk
    rw [aget_memo _ hk]
    exact mem_absB (mem_combB hz hco _ _ _ fun f hf => by rw [mP f hf]; exact mem_coefD (repP r f) k)
  have hbcm : ∀ k < 139, (aget (memo 139 fun k => absB (combB (aget (memo 30 (lstQ r)))
      (fun L => coefC L k) R)) k).Mem |bc k| := by
    intro k hk
    rw [aget_memo _ hk]
    exact mem_absB (mem_combB hz hco _ _ _ fun f hf => by rw [mQ f hf]; exact mem_coefC (repQ r f) k)
  have hbdm : ∀ k < 139, (aget (memo 139 fun k => absB (combB (aget (memo 30 (lstQ r)))
      (fun L => coefD L k) R)) k).Mem |bd k| := by
    intro k hk
    rw [aget_memo _ hk]
    exact mem_absB (mem_combB hz hco _ _ _ fun f hf => by rw [mQ f hf]; exact mem_coefD (repQ r f) k)
  have hCp : (combB (aget (memo 30 (lstP r))) (fun L => L.C) R).Mem (combD (fundP x) y1 co).C :=
    mem_combB hz hco (aget (memo 30 (lstP r))) (fun L => L.C) (fun f => (fundP x f).C) fun f hf => by
      rw [mP f hf, (dt f).1.1]; exact (repP r f).C
  have hCq : (combB (aget (memo 30 (lstQ r))) (fun L => L.C) R).Mem (combD (fundQ x) y2 co).C :=
    mem_combB hz hco (aget (memo 30 (lstQ r))) (fun L => L.C) (fun f => (fundQ x f).C) fun f hf => by
      rw [mQ f hf, (dt f).2.1]; exact (repQ r f).C
  have heta := mem_rowEta hz hco
  rw [← hη] at heta
  unfold rowTail at h
  dsimp only at h
  rw [decide_eq_true_iff] at h
  have hlowm : (sumRB (fun k => if n0Nat k ≤ 88 then
        aget (memo 139 fun k => absB (combB (aget (memo 30 (lstP r))) (fun L => coefC L k) R)) k *
            RB.ofFrac 4 ((179 - 2 * n0Nat k) * (179 - 2 * n0Nat k)) +
          aget (memo 139 fun k => absB (combB (aget (memo 30 (lstP r))) (fun L => coefD L k) R)) k *
            RB.ofFrac 2 (179 - 2 * n0Nat k)
      else RB.zero) 139).Mem (lowS c d) := by
    refine mem_sumRB fun n hn => ?_
    split
    · rename_i h88
      have h1 : 0 < 179 - 2 * n0Nat n := by omega
      have h2 : 0 < (179 - 2 * n0Nat n) * (179 - 2 * n0Nat n) := Nat.mul_pos h1 h1
      have c4 := RB.mem_ofFrac 4 h2
      have c2 := RB.mem_ofFrac 2 h1
      have e : ((179 - 2 * n0Nat n : ℕ) : ℝ) = 2 * (179 / 2 - n0Nat n) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hpos : (0 : ℝ) < 179 / 2 - n0Nat n := by
        have : (n0Nat n : ℝ) ≤ 88 := by exact_mod_cast h88
        linarith
      have h3 := RB.mem_add (RB.mem_mul (hac n hn) c4) (RB.mem_mul (had n hn) c2)
      have e2 : |c n| / (179 / 2 - (n0Nat n : ℝ)) ^ 2 + |d n| / (179 / 2 - (n0Nat n : ℝ)) =
          |c n| * (((4 : ℤ) : ℝ) / (((179 - 2 * n0Nat n) * (179 - 2 * n0Nat n) : ℕ) : ℝ)) +
          |d n| * (((2 : ℤ) : ℝ) / ((179 - 2 * n0Nat n : ℕ) : ℝ)) := by
        rw [Nat.cast_mul, e]
        have := hpos.ne'
        push_cast
        field_simp
        ring
      rw [e2]; exact h3
    · exact RB.mem_zero
  have hhighm : (sumRB (fun k => if n0Nat k ≤ 88 then RB.zero else
        aget (memo 139 fun k => absB (combB (aget (memo 30 (lstP r))) (fun L => coefC L k) R)) k +
          aget (memo 139 fun k => absB (combB (aget (memo 30 (lstP r))) (fun L => coefD L k) R)) k)
      139).Mem (highS c d) := by
    refine mem_sumRB fun n hn => ?_
    split
    · exact RB.mem_zero
    · exact RB.mem_add (hac n hn) (had n hn)
  have hnqm : (sumRB (fun k =>
        aget (memo 139 fun k => absB (combB (aget (memo 30 (lstQ r))) (fun L => coefC L k) R)) k +
          aget (memo 139 fun k => absB (combB (aget (memo 30 (lstQ r))) (fun L => coefD L k) R)) k)
      139).Mem (∑ k ∈ Finset.range 139, (|bc k| + |bd k|)) :=
    mem_sumRB fun n hn => RB.mem_add (hbcm n hn) (hbdm n hn)
  have hexp : (rbexp (-(kenvR * RB.ofFrac 179 2))).Mem
      (Real.exp (-(1877 / 10000 * (179 / 2)))) := by
    have h := RB.mem_ofFrac 179 (q := 2) (by norm_num)
    exact mem_rbexp (RB.mem_neg (RB.mem_mul mem_kenvR (by simpa using h)))
  have hth : (RB.ofFrac 1 1000).Mem (1 / 1000) := by
    have h := RB.mem_ofFrac 1 (q := 1000) (by norm_num)
    simpa using h
  have hZm := RB.mem_add (RB.mem_add
    (RB.mem_mul (RB.mem_mulInt 198 (RB.mem_add hhighm heta)) (RB.mem_mul mem_piR mem_piR))
    (RB.mem_mul (RB.mem_mul (RB.mem_mul (RB.mem_add (RB.mem_mulInt 25 (mem_absB hCq))
      (RB.mem_mulInt 198 (RB.mem_add hnqm heta))) mem_c29) (RB.mem_mul mem_c1173 mem_c1173)) hexp))
    hth
  have hall := RB.lo_le (RB.mem_sub (RB.mem_sub (RB.mem_sub hCp hlowm) heta) hZm)
  have hpos : (0 : ℝ) < (((combD (fundP x) y1 co).C - lowS c d - η) -
      (((198 : ℤ) : ℝ) * (highS c d + η) * (π * π) +
        (((25 : ℤ) : ℝ) * |(combD (fundQ x) y2 co).C| +
          ((198 : ℤ) : ℝ) * (∑ k ∈ Finset.range 139, (|bc k| + |bd k|) + η)) *
          (29 / 10) * (1173 / 100 * (1173 / 100)) * Real.exp (-(1877 / 10000 * (179 / 2))) +
        1 / 1000)) * 2 ^ 80 := by
    refine lt_of_lt_of_le ?_ hall
    exact_mod_cast h
  have hpos' := pos_of_mul_pos_left hpos (by positivity)
  push_cast at hpos'
  have e0 : (combD (fundP x) y1 co).c₀ = c 0 :=
    combR_congr hlt (w := fun f => (fundP x f).c₀)
      (w' := fun f => cR (fundP (refX r) f) 0 (lstP r f).co) fun f _ => by
        rw [(dt f).1.2.1]; simp [cR]
  have e1 : (combD (fundP x) y1 co).d₀ = d 0 :=
    combR_congr hlt (w := fun f => (fundP x f).d₀)
      (w' := fun f => dR' (fundP (refX r) f) 0 (lstP r f).co) fun f _ => by
        rw [(dt f).1.2.2]; simp [dR']
  have e2 : (combD (fundQ x) y2 co).c₀ = bc 0 :=
    combR_congr hlt (w := fun f => (fundQ x f).c₀)
      (w' := fun f => cR (fundQ (refX r) f) 0 (lstQ r f).co) fun f _ => by
        rw [(dt f).2.2.1]; simp [cR]
  have e3 : (combD (fundQ x) y2 co).d₀ = bd 0 :=
    combR_congr hlt (w := fun f => (fundQ x f).d₀)
      (w' := fun f => dR' (fundQ (refX r) f) 0 (lstQ r f).co) fun f _ => by
        rw [(dt f).2.2.2]; simp [dR']
  have hfin := tail_core ok hP (p := combD (fundP x) y1 co) (q := combD (fundQ x) y2 co)
    (c := c) (d := d) (bc := bc) (bd := bd) (η := η)
    e0 e1 hp e2 e3 hq (by linarith) hU hU2
    (fun n hn => ⟨by rw [← combJ_eq, ← add_assoc]; exact hnode n hn 0 (by norm_num),
      by rw [← combJ_eq, ← add_assoc]; exact hnode n hn 1 (by norm_num)⟩) hs hne
  rw [add_assoc, combJ_eq]
  exact hfin

end row

end LJCheck
