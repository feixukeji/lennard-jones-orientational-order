import LJLocal.Rigidity
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The compactness gap lemma
-/

open Filter Topology

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

/-- Decay of the potential away from the origin. -/
lemma abs_V_le : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, aLJ / 2 ≤ r → |V r| ≤ C * ((1 + r ^ 2) ^ 3)⁻¹ := by
  have ha := aLJ_pos
  set ρ := aLJ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨((ρ ^ 6)⁻¹ + 2) * (1 + (ρ ^ 2)⁻¹) ^ 3, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le hρ0 hr
  have h6 : ρ ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ hρ0.le hr 6
  have h7 : (r ^ 6)⁻¹ ≤ (ρ ^ 6)⁻¹ := inv_anti₀ (by positivity) h6
  have e : V r = (r ^ 6)⁻¹ * ((r ^ 6)⁻¹ - 2) := by
    unfold V
    rw [show r ^ 12 = (r ^ 6) ^ 2 by ring]
    have : r ^ 6 ≠ 0 := by positivity
    field_simp
  have h8 : |V r| ≤ (r ^ 6)⁻¹ * ((ρ ^ 6)⁻¹ + 2) := by
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (r ^ 6)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (r ^ 6)⁻¹ := by positivity
    rw [abs_le]
    constructor <;> linarith [inv_nonneg.mpr (pow_nonneg hρ0.le 6)]
  have h9 : (1 + r ^ 2) ^ 3 ≤ ((1 + (ρ ^ 2)⁻¹) * r ^ 2) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : 1 ≤ (ρ ^ 2)⁻¹ * r ^ 2 := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hρ0.le hr 2
    linarith
  have h10 : (r ^ 6)⁻¹ ≤ (1 + (ρ ^ 2)⁻¹) ^ 3 * ((1 + r ^ 2) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine h9.trans (le_of_eq ?_)
    ring
  refine h8.trans ?_
  have := mul_le_mul_of_nonneg_right h10 (show 0 ≤ (ρ ^ 6)⁻¹ + 2 by positivity)
  refine this.trans (le_of_eq ?_)
  ring

/-- `(1 + r²)⁻³ ≤ (1 + r²)⁻²`. -/
lemma inv_cube_le_inv_sq (r : ℝ) : ((1 + r ^ 2) ^ 3)⁻¹ ≤ ((1 + r ^ 2) ^ 2)⁻¹ := by
  have : 1 ≤ 1 + r ^ 2 := by nlinarith
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (by norm_num))

/-- Uniform gap: a finite set with almost integral squared distances which is not hexagonal at
the origin has local energy at least `2 e_tri + c`. -/
lemma gap (D : AuxData) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20) :
    ∃ τ c : ℝ, 0 < τ ∧ 0 < c ∧ ∀ (P : Finset Plane) (h0 : (0 : Plane) ∈ P),
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ n : ℕ, 1 ≤ n ∧ |‖p - q‖ ^ 2 / aLJ ^ 2 - n| < τ) →
      ¬ IsHex δ (Subtype.val : P → Plane) ⟨0, h0⟩ → 2 * eTri + c ≤ ∑ p ∈ P, V ‖p‖ := by
  classical
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  have hτpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 2) := fun j => by positivity
  have hcpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose P h0 hP hnot hsum using fun j : ℕ => hcon _ _ (hτpos j) (hcpos j)
  set s : ℝ := aLJ / 2 with hs
  have hs0 : 0 < s := by positivity
  -- at most one point in each cell
  have hsep : ∀ j, ∀ p ∈ P j, ∀ q ∈ P j, p ≠ q → aLJ ^ 2 / 2 < ‖p - q‖ ^ 2 := by
    intro j p hp q hq hne
    obtain ⟨n, hn, h⟩ := hP j p hp q hq hne
    have h1 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := (abs_lt.mp h).1
    have h4 : 1 / 2 < ‖p - q‖ ^ 2 / aLJ ^ 2 := by linarith
    rw [lt_div_iff₀ ha2] at h4
    linarith
  have hcell : ∀ j, ∀ p ∈ P j, ∀ q ∈ P j, cellIdx s p = cellIdx s q → p = q := by
    intro j p hp q hq e
    by_contra hne
    have h1 := norm_sq_lt_of_cellIdx_eq hs0 e
    have h2 := hsep j p hp q hq hne
    have h3 : 2 * s ^ 2 = aLJ ^ 2 / 2 := by rw [hs]; ring
    linarith
  -- encoding
  set corner : ℤ × ℤ → Plane := fun k => !₂[(k.1 : ℝ) * s, (k.2 : ℝ) * s] with hcorner
  set box : ℤ × ℤ → Set Plane := fun k =>
    {v | ((k.1 : ℝ) * s ≤ v 0 ∧ v 0 ≤ ((k.1 : ℝ) + 1) * s) ∧
      ((k.2 : ℝ) * s ≤ v 1 ∧ v 1 ≤ ((k.2 : ℝ) + 1) * s)} with hbox
  have hboxc : ∀ k, IsCompact (box k) := by
    intro k
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c0 : Continuous fun v : Plane => v 0 := PiLp.continuous_apply 2 _ 0
      have c1 : Continuous fun v : Plane => v 1 := PiLp.continuous_apply 2 _ 1
      exact ((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const)).inter
        ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : Plane))
        (r := (|(k.1 : ℝ)| + 1) * s + (|(k.2 : ℝ)| + 1) * s)).subset (fun v hv => ?_)
      rw [mem_closedBall_zero_iff]
      have b0 : |v 0| ≤ (|(k.1 : ℝ)| + 1) * s := by
        have h1 := neg_abs_le (k.1 : ℝ)
        have h2 := le_abs_self (k.1 : ℝ)
        rw [abs_le]
        constructor <;> nlinarith [hv.1.1, hv.1.2]
      have b1 : |v 1| ≤ (|(k.2 : ℝ)| + 1) * s := by
        have h1 := neg_abs_le (k.2 : ℝ)
        have h2 := le_abs_self (k.2 : ℝ)
        rw [abs_le]
        constructor <;> nlinarith [hv.2.1, hv.2.2]
      have h3 : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
        rw [norm_sq_coord, ← sq_abs (v 0), ← sq_abs (v 1)]
        nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
      have h4 := (pow_le_pow_iff_left₀ (norm_nonneg v) (by positivity) two_ne_zero).mp h3
      linarith
  have hcornerbox : ∀ k, corner k ∈ box k := by
    intro k
    simp only [hbox, hcorner, Set.mem_setOf_eq, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> nlinarith
  have hinbox : ∀ v : Plane, v ∈ box (cellIdx s v) := by
    intro v
    have key : ∀ t : ℝ, (⌊t / s⌋ : ℝ) * s ≤ t ∧ t ≤ ((⌊t / s⌋ : ℝ) + 1) * s := by
      intro t
      have h1 := Int.floor_le (t / s)
      have h2 := (Int.lt_floor_add_one (t / s)).le
      rw [le_div_iff₀ hs0] at h1
      rw [div_le_iff₀ hs0] at h2
      exact ⟨h1, h2⟩
    exact ⟨key (v 0), key (v 1)⟩
  set g : ℕ → ℤ × ℤ → Bool × Plane := fun j k =>
    if h : ∃ p ∈ P j, cellIdx s p = k then (true, h.choose) else (false, corner k) with hg
  have g_true : ∀ j k, (g j k).1 = true → (g j k).2 ∈ P j ∧ cellIdx s (g j k).2 = k := by
    intro j k h
    simp only [hg] at h ⊢
    split at h
    · rename_i hex
      rw [dif_pos hex]
      exact hex.choose_spec
    · exact absurd h Bool.false_ne_true
  have g_mem : ∀ j, ∀ p ∈ P j, g j (cellIdx s p) = (true, p) := by
    intro j p hp
    have hex : ∃ q ∈ P j, cellIdx s q = cellIdx s p := ⟨p, hp, rfl⟩
    simp only [hg]
    rw [dif_pos hex]
    exact congrArg (Prod.mk true) (hcell j _ hex.choose_spec.1 p hp hex.choose_spec.2)
  have g_box : ∀ j, g j ∈ Set.pi Set.univ fun k => (Set.univ : Set Bool) ×ˢ box k := by
    intro j k _
    refine ⟨Set.mem_univ _, ?_⟩
    by_cases h : (g j k).1 = true
    · have := (g_true j k h).2
      have h2 := hinbox (g j k).2
      rwa [this] at h2
    · have : g j k = (false, corner k) := by
        simp only [hg] at h ⊢
        split
        · rename_i hex; rw [dif_pos hex] at h; exact absurd rfl h
        · rfl
      rw [this]; exact hcornerbox k
  have hcomp : IsCompact (Set.pi Set.univ fun k => (Set.univ : Set Bool) ×ˢ box k) :=
    isCompact_univ_pi fun k => isCompact_univ.prod (hboxc k)
  obtain ⟨gl, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq g_box
  have hlimk : ∀ k, Tendsto (fun n => g (φ n) k) atTop (𝓝 (gl k)) :=
    fun k => tendsto_pi_nhds.mp hlim k
  have hflag : ∀ k, ∀ᶠ n in atTop, (g (φ n) k).1 = (gl k).1 := by
    intro k
    have := (continuous_fst.tendsto _).comp (hlimk k)
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  have hpos : ∀ k, Tendsto (fun n => (g (φ n) k).2) atTop (𝓝 (gl k).2) :=
    fun k => (continuous_snd.tendsto _).comp (hlimk k)
  set K := {k : ℤ × ℤ // (gl k).1 = true} with hK
  set μ : K → Plane := fun k => (gl k.1).2 with hμ
  have hev : ∀ k : K, ∀ᶠ n in atTop, (g (φ n) k.1).1 = true := by
    intro k
    filter_upwards [hflag k.1] with n hn
    rw [hn, k.2]
  -- the origin
  have hz : cellIdx s (0 : Plane) = (0, 0) := by
    simp [cellIdx]
  have hg00 : ∀ n, g (φ n) (0, 0) = (true, 0) := by
    intro n
    rw [← hz]
    exact g_mem _ _ (h0 _)
  have hgl00 : gl (0, 0) = (true, 0) := by
    refine tendsto_nhds_unique (hlimk (0, 0)) ?_
    rw [show (fun n => g (φ n) (0, 0)) = fun _ => (true, 0) from funext hg00]
    exact tendsto_const_nhds
  set k0 : K := ⟨(0, 0), by rw [hgl00]⟩ with hk0
  have hμ0 : μ k0 = 0 := by change (gl (0, 0)).2 = 0; rw [hgl00]
  have hτ0 : Tendsto (fun n => (1 : ℝ) / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr (fun j => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact h1.comp hφ.tendsto_atTop
  -- integrality of the limit
  have hintn : ∀ k k' : K, k ≠ k' → ∃ n : ℕ, 1 ≤ n ∧ ‖μ k - μ k'‖ ^ 2 = aLJ ^ 2 * n := by
    intro k k' hne
    set r : ℝ := ‖μ k - μ k'‖ ^ 2 / aLJ ^ 2 with hr
    have hlimr : Tendsto (fun n => ‖(g (φ n) k.1).2 - (g (φ n) k'.1).2‖ ^ 2 / aLJ ^ 2) atTop
        (𝓝 r) := (((hpos k.1).sub (hpos k'.1)).norm.pow 2).div_const _
    have hev2 : ∀ᶠ n in atTop, ∃ m : ℕ, 1 ≤ m ∧
        |‖(g (φ n) k.1).2 - (g (φ n) k'.1).2‖ ^ 2 / aLJ ^ 2 - m| < 1 / ((φ n : ℝ) + 2) := by
      filter_upwards [hev k, hev k'] with n h1 h2
      have m1 := g_true _ _ h1
      have m2 := g_true _ _ h2
      refine hP _ _ m1.1 _ m2.1 (fun e => hne (Subtype.ext ?_))
      rw [← m1.2, e, m2.2]
    have hclosed : IsClosed (Set.range (fun z : ℤ => (z : ℝ)) ∩ Set.Ici 1) :=
      Int.isClosedEmbedding_coe_real.isClosed_range.inter isClosed_Ici
    have hmem : r ∈ Set.range (fun z : ℤ => (z : ℝ)) ∩ Set.Ici 1 := by
      have hd : ∀ n, ∃ m : ℝ, m ∈ Set.range (fun z : ℤ => (z : ℝ)) ∩ Set.Ici 1 ∧
          ((∃ m : ℕ, 1 ≤ m ∧ |‖(g (φ n) k.1).2 - (g (φ n) k'.1).2‖ ^ 2 / aLJ ^ 2 - m| <
              1 / ((φ n : ℝ) + 2)) →
            |‖(g (φ n) k.1).2 - (g (φ n) k'.1).2‖ ^ 2 / aLJ ^ 2 - m| < 1 / ((φ n : ℝ) + 2)) := by
        intro n
        by_cases h : ∃ m : ℕ, 1 ≤ m ∧ |‖(g (φ n) k.1).2 - (g (φ n) k'.1).2‖ ^ 2 / aLJ ^ 2 - m| <
              1 / ((φ n : ℝ) + 2)
        · obtain ⟨m, hm, h'⟩ := h
          refine ⟨m, ⟨⟨m, by push_cast; rfl⟩, ?_⟩, fun _ => h'⟩
          exact Set.mem_Ici.mpr (by exact_mod_cast hm)
        · exact ⟨1, ⟨⟨1, by simp⟩, le_refl (1 : ℝ)⟩, fun h' => absurd h' h⟩
      choose m hm hm' using hd
      have hlimm : Tendsto m atTop (𝓝 r) := by
        have hdiff : Tendsto (fun n => ‖(g (φ n) k.1).2 - (g (φ n) k'.1).2‖ ^ 2 / aLJ ^ 2 - m n)
            atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hτ0
          filter_upwards [hev2] with n hn
          rw [Real.norm_eq_abs]
          exact (hm' n hn).le
        have := hlimr.sub hdiff
        rw [sub_zero] at this
        exact this.congr (fun n => by ring)
      exact hclosed.mem_of_tendsto hlimm (Eventually.of_forall hm)
    obtain ⟨⟨z, hz'⟩, h1⟩ := hmem
    have hz1 : (1 : ℤ) ≤ z := by
      have : (1 : ℝ) ≤ z := by
        have h2 : (1 : ℝ) ≤ r := h1
        simp only at hz'
        rwa [hz']
      exact_mod_cast this
    refine ⟨z.toNat, by omega, ?_⟩
    have e1 : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
    simp only at hz'
    rw [e1, hz', hr]
    field_simp
  have hμinj : Function.Injective μ := by
    intro k k' e
    by_contra hne
    obtain ⟨n, hn, h⟩ := hintn k k' hne
    rw [e, sub_self, norm_zero] at h
    have : (0 : ℝ) < aLJ ^ 2 * n := mul_pos ha2 (by exact_mod_cast hn)
    rw [← h] at this
    simp at this
  have hμint : ∀ k k' : K, ∃ m : ℤ, ‖μ k - μ k'‖ ^ 2 = aLJ ^ 2 * m := by
    intro k k'
    by_cases h : k = k'
    · subst h; exact ⟨0, by simp⟩
    · obtain ⟨n, _, e⟩ := hintn k k' h
      exact ⟨n, by rw [e]; push_cast; rfl⟩
  -- domination
  obtain ⟨CV, hCV, hV⟩ := abs_V_le
  set Cs : ℝ := (3 + 2 / s ^ 2) ^ 2 with hCs
  set F : Bool × Plane → ℝ := fun q => if q.1 = true then V ‖q.2‖ else 0 with hF
  set bound : ℤ × ℤ → ℝ := fun k => CV * (Cs * gm k) with hbound
  have hbsum : Summable bound := (summable_gm.mul_left Cs).mul_left CV
  have hbound0 : ∀ k, 0 ≤ bound k := fun k => by
    have := gm_nonneg k
    positivity
  have hV0 : V 0 = 0 := by simp [V]
  have hdom : ∀ n k, ‖F (g (φ n) k)‖ ≤ bound k := by
    intro n k
    simp only [hF]
    split
    swap
    · rw [norm_zero]; exact hbound0 k
    rename_i h
    obtain ⟨hmem, hc⟩ := g_true _ _ h
    set p := (g (φ n) k).2 with hp
    by_cases hp0 : p = 0
    · rw [hp0, norm_zero, hV0, norm_zero]; exact hbound0 k
    have h1 := hsep _ _ hmem _ (h0 _) hp0
    rw [sub_zero] at h1
    have h2 : aLJ / 2 ≤ ‖p‖ := by
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
      nlinarith
    rw [Real.norm_eq_abs]
    refine (hV _ h2).trans (mul_le_mul_of_nonneg_left ?_ hCV.le)
    refine (inv_cube_le_inv_sq _).trans ?_
    have := cell_decay hs0 p
    rwa [hc] at this
  have hptw : ∀ k, Tendsto (fun n => F (g (φ n) k)) atTop (𝓝 (F (gl k))) := by
    intro k
    by_cases hk : (gl k).1 = true
    swap
    · have h1 : F (gl k) = 0 := by simp only [hF]; rw [if_neg hk]
      rw [h1]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hflag k] with n hn
      simp only [hF]
      rw [if_neg (by rw [hn]; exact hk)]
    by_cases hk00 : k = (0, 0)
    · subst hk00
      rw [hgl00]
      rw [show (fun n => F (g (φ n) (0, 0))) = fun _ => F (true, 0) from
        funext fun n => by rw [hg00]]
      exact tendsto_const_nhds
    have h1 : F (gl k) = V ‖(gl k).2‖ := by simp only [hF]; rw [if_pos hk]
    have hne : (⟨k, hk⟩ : K) ≠ k0 := fun e => hk00 (congrArg Subtype.val e)
    have hnz : ‖(gl k).2‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro e
      exact hne (hμinj (by rw [hμ0]; exact e))
    have hVc : ContinuousAt V ‖(gl k).2‖ := by
      unfold V
      exact ((continuousAt_id.pow 12).inv₀ (pow_ne_zero _ hnz)).sub
        (((continuousAt_id.pow 6).inv₀ (pow_ne_zero _ hnz)).const_mul 2)
    rw [h1]
    refine (hVc.tendsto.comp (hpos k).norm).congr' ?_
    filter_upwards [hflag k] with n hn
    simp only [hF, Function.comp_apply]
    rw [if_pos (by rw [hn]; exact hk)]
  have htend := tendsto_tsum_of_dominated_convergence (f := fun n k => F (g (φ n) k))
    (g := fun k => F (gl k)) hbsum hptw (Eventually.of_forall fun n k => hdom n k)
  have hfin : ∀ n, ∑' k, F (g (φ n) k) = ∑ p ∈ P (φ n), V ‖p‖ := by
    intro n
    rw [tsum_eq_sum (s := (P (φ n)).image (cellIdx s))]
    · rw [Finset.sum_image (fun p hp q hq e => hcell _ p hp q hq e)]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [g_mem _ p hp]
      simp [hF]
    · intro k hk
      simp only [hF]
      rw [if_neg]
      intro h
      obtain ⟨hmem, hc⟩ := g_true _ _ h
      exact hk (Finset.mem_image.mpr ⟨_, hmem, hc⟩)
  have hlimit : ∑' k, F (gl k) ≤ 2 * eTri := by
    have h1 : Tendsto (fun n => 2 * eTri + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (2 * eTri + 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add _
    rw [add_zero] at h1
    refine le_of_tendsto_of_tendsto' htend h1 (fun n => ?_)
    rw [hfin]
    exact (hsum (φ n)).le
  -- transfer to `K`
  have hsuppK : Function.support (fun k => F (gl k)) ⊆ {k | (gl k).1 = true} := by
    intro k hk
    by_contra h
    exact hk (by simp only [hF]; rw [if_neg (show ¬ (gl k).1 = true from h)])
  have hFμ : ∀ k : K, F (gl k.1) = V ‖μ k‖ := fun k => by
    simp only [hF]; rw [if_pos k.2]
  have hFsum : Summable (fun k => F (gl k)) := by
    refine Summable.of_norm_bounded hbsum (fun k => ?_)
    exact le_of_tendsto (hptw k).norm (Eventually.of_forall fun n => hdom n k)
  have hμsum : Summable (fun k : K => V ‖μ k‖) := by
    refine (hFsum.comp_injective (i := (Subtype.val : K → ℤ × ℤ)) Subtype.val_injective).congr
      (fun k => ?_)
    exact hFμ k
  have hμle : ∑' k : K, V ‖μ k‖ ≤ 2 * eTri := by
    have h1 : ∑' k : K, F (gl k.1) = ∑' k, F (gl k) :=
      tsum_subtype_eq_of_support_subset hsuppK
    rw [tsum_congr hFμ] at h1
    rw [h1]; exact hlimit
  obtain ⟨Q, hQ⟩ := rigidity D μ hμinj k0 hμ0 hμint hμsum hμle
  -- the limit is hexagonal, hence so are the approximants
  have hex : ∀ c : ℤ × ℤ, ∃ k : K, μ k = Q (ev c) := by
    intro c
    have : Q (ev c) ∈ Set.range μ := hQ ▸ ⟨c, rfl⟩
    exact this
  choose kc hkc using hex
  have hkc0 : ∀ c ∈ firstShell, kc c ≠ k0 := by
    intro c hc e
    have h1 := hkc c
    rw [e, hμ0] at h1
    have h2 := congrArg norm h1
    rw [norm_zero, Q.norm_map, norm_ev_unit hc] at h2
    exact ha.ne h2
  have E1 : ∀ᶠ n in atTop, ∀ c ∈ firstShell,
      (g (φ n) (kc c).1).1 = true ∧ ‖(g (φ n) (kc c).1).2 - Q (ev c)‖ ≤ δ * aLJ := by
    rw [eventually_all_finset]
    intro c _
    have h1 := hpos (kc c).1
    rw [show (gl (kc c).1).2 = Q (ev c) from hkc c] at h1
    have h2 := (h1.sub_const (Q (ev c))).norm
    rw [sub_self, norm_zero] at h2
    filter_upwards [hev (kc c), h2.eventually (eventually_le_nhds (show (0:ℝ) < δ * aLJ by
      positivity))] with n a b
    exact ⟨a, b⟩
  set W : Finset (ℤ × ℤ) := Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4 with hW
  have E2 : ∀ᶠ n in atTop, ∀ k ∈ W, (g (φ n) k).1 = (gl k).1 ∧
      ((gl k).1 = true → 13 / 10 * aLJ < ‖(gl k).2‖ →
        13 / 10 * aLJ < ‖(g (φ n) k).2‖) := by
    rw [eventually_all_finset]
    intro k _
    refine (hflag k).and ?_
    by_cases h : 13 / 10 * aLJ < ‖(gl k).2‖
    · filter_upwards [(hpos k).norm.eventually (eventually_gt_nhds h)] with n hn _ _
      exact hn
    · exact Eventually.of_forall fun n _ h' => absurd h' h
  obtain ⟨n, hn1, hn2⟩ := (E1.and E2).exists
  refine hnot (φ n) ?_
  have hνmem : ∀ c ∈ firstShell, (g (φ n) (kc c).1).2 ∈ P (φ n) :=
    fun c hc => (g_true _ _ (hn1 c hc).1).1
  set ν : ℤ × ℤ → P (φ n) := fun c =>
    if h : (g (φ n) (kc c).1).2 ∈ P (φ n) then ⟨_, h⟩ else ⟨0, h0 _⟩ with hν
  have hνval : ∀ c ∈ firstShell, (ν c).1 = (g (φ n) (kc c).1).2 := by
    intro c hc
    simp only [hν]
    rw [dif_pos (hνmem c hc)]
  refine ⟨Q, ν, ⟨fun c hc => ?_, fun j hj hd => ?_⟩⟩
  · constructor
    · intro e
      have h1 := congrArg Subtype.val e
      rw [hνval c hc] at h1
      have h2 := (g_true _ _ (hn1 c hc).1).2
      rw [h1] at h2
      change cellIdx s (0 : Plane) = _ at h2
      rw [hz] at h2
      exact hkc0 c hc (Subtype.ext h2.symm)
    · rw [hνval c hc]
      change ‖(g (φ n) (kc c).1).2 - (0 : Plane) - Q (ev c)‖ ≤ _
      rw [sub_zero]
      exact (hn1 c hc).2
  · change ‖j.1 - (0 : Plane)‖ ≤ _ at hd
    rw [sub_zero] at hd
    have hj0 : j.1 ≠ 0 := fun e => hj (Subtype.ext e)
    set k := cellIdx s j.1 with hk
    have hkW : k ∈ W := by
      have key : ∀ t : ℝ, |t| ≤ 13 / 10 * aLJ → -4 ≤ ⌊t / s⌋ ∧ ⌊t / s⌋ ≤ 4 := by
        intro t ht
        have h1 := abs_le.mp ht
        constructor
        · rw [Int.le_floor, le_div_iff₀ hs0]
          push_cast
          rw [hs]; linarith [h1.1]
        · have : ⌊t / s⌋ < 5 := by
            rw [Int.floor_lt, div_lt_iff₀ hs0]
            push_cast
            rw [hs]; linarith [h1.2]
          omega
      have c0 : |j.1 0| ≤ 13 / 10 * aLJ := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le j.1 0).trans hd
      have c1 : |j.1 1| ≤ 13 / 10 * aLJ := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le j.1 1).trans hd
      rw [hW, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨key _ c0, key _ c1⟩
    have hgj := g_mem _ j.1 j.2
    rw [← hk] at hgj
    obtain ⟨f1, f2⟩ := hn2 k hkW
    rw [hgj] at f1 f2
    have hglk : (gl k).1 = true := f1.symm
    have hsmall : ‖(gl k).2‖ ≤ 13 / 10 * aLJ := by
      by_contra h
      exact absurd (f2 hglk (not_le.mp h)) (not_lt.mpr hd)
    obtain ⟨c, hc⟩ : (gl k).2 ∈ Set.range (fun p => Q (ev p)) := hQ ▸ ⟨⟨k, hglk⟩, rfl⟩
    simp only at hc
    have hcn : ‖ev c‖ ≤ 13 / 10 * aLJ := by
      rw [← Q.norm_map, hc]; exact hsmall
    have hc1 : hexNat c < 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hcn 2
      rw [norm_ev_sq] at h1
      have : (hexNat c : ℝ) < 2 := by
        by_contra h
        have := mul_le_mul_of_nonneg_left (not_lt.mp h) ha2.le
        nlinarith
      exact_mod_cast this
    have hc0 : hexNat c ≠ 0 := by
      intro h
      have h1 : ‖ev c‖ ^ 2 = 0 := by rw [norm_ev_sq, h]; simp
      have h2 : ev c = 0 := by simpa using h1
      rw [h2, map_zero] at hc
      have h3 : (⟨k, hglk⟩ : K) = k0 := hμinj (by rw [hμ0]; exact hc.symm)
      have h4 : k = (0, 0) := congrArg Subtype.val h3
      rw [h4, hg00] at hgj
      exact hj0 (congrArg Prod.snd hgj).symm
    have hcs : c ∈ firstShell := (firstShell_iff c).mp (by omega)
    have h3 : (⟨k, hglk⟩ : K) = kc c := hμinj (by rw [hkc]; exact hc.symm)
    have h4 : k = (kc c).1 := congrArg Subtype.val h3
    refine ⟨c, hcs, Subtype.ext ?_⟩
    rw [hνval c hcs, ← h4, hgj]

end LJ.Local
