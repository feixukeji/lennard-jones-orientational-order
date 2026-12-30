import LJLocal.Local
import LJLocal.Order
import LJLocal.Tri
import Mathlib.MeasureTheory.Function.Floor

/-!
# The volume lemma
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

/-- The numerical premise not contained in `AuxData`: `w = V - h` grows at least quadratically
at the first shell.  (Numerically `κ = 4.70` works on `|s - 1| ≤ 1/50`.) -/
def QuadContact (D : AuxData) : Prop :=
  ∃ κ τ : ℝ, 0 < κ ∧ 0 < τ ∧ ∀ s, |s - 1| ≤ τ → κ * (s - 1) ^ 2 ≤ W s - D.main.f s

/-- The six unit vectors in cyclic order. -/
def shellE : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

def lab (p : ℤ × ℤ) : Fin 6 :=
  if p = (1, 0) then 0 else if p = (0, 1) then 1 else if p = (-1, 1) then 2
  else if p = (-1, 0) then 3 else if p = (0, -1) then 4 else 5

lemma shellE_mem : ∀ k, shellE k ∈ firstShell := by decide
lemma shellE_lab : ∀ p ∈ firstShell, shellE (lab p) = p := by decide
lemma lab_shellE : ∀ k, lab (shellE k) = k := by decide
lemma shellE_succ : ∀ k, shellE (k + 1) - shellE k ∈ firstShell := by decide

lemma HexData.congr {ι : Type*} {δ : ℝ} {y : ι → Plane} {i : ι} {Q : Plane ≃ₗᵢ[ℝ] Plane}
    {ν ν' : ℤ × ℤ → ι} (h : HexData δ y i Q ν) (e : ∀ p ∈ firstShell, ν p = ν' p) :
    HexData δ y i Q ν' := by
  refine ⟨fun p hp => e p hp ▸ h.near p hp, fun j hj hd => ?_⟩
  obtain ⟨p, hp, h1⟩ := h.cover j hj hd
  exact ⟨p, hp, (e p hp).symm.trans h1⟩

variable {N : ℕ}

/-- The data `(H, ν)` are those of the configuration `x`. -/
def Realizes (δ : ℝ) (x : Fin N → Plane) (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Fin N) :
    Prop :=
  (∀ i, i ∈ H ↔ IsHex δ x i) ∧
    ∀ i ∈ H, ∃ Q, HexData δ x i Q (fun p => ν i (lab p))

section Facts

variable {δ : ℝ} {x : Fin N → Plane} {H : Finset (Fin N)} {ν : Fin N → Fin 6 → Fin N}

lemma Realizes.near (h : Realizes δ x H ν) {i : Fin N} (hi : i ∈ H) :
    ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∀ k, ν i k ≠ i ∧
      ‖x (ν i k) - x i - Q (ev (shellE k))‖ ≤ δ * aLJ := by
  obtain ⟨Q, hQ⟩ := h.2 i hi
  refine ⟨Q, fun k => ?_⟩
  have := hQ.near (shellE k) (shellE_mem k)
  rwa [lab_shellE] at this

lemma Realizes.injective (h : Realizes δ x H ν) (hδ : δ ≤ 1 / 20) {i : Fin N} (hi : i ∈ H) :
    Function.Injective (ν i) := by
  obtain ⟨Q, hQ⟩ := h.2 i hi
  intro k l e
  have := hQ.label_injOn hδ (shellE_mem k) (shellE_mem l) (by
    change ν i (lab (shellE k)) = ν i (lab (shellE l))
    rw [lab_shellE, lab_shellE, e])
  have := congrArg lab this
  rwa [lab_shellE, lab_shellE] at this

lemma Realizes.dist_nbr (h : Realizes δ x H ν) (hδ : δ ≤ 1 / 20) {i : Fin N} (hi : i ∈ H)
    (k : Fin 6) : ‖x (ν i k) - x i‖ ≤ 13 / 10 * aLJ := by
  obtain ⟨Q, hQ⟩ := h.2 i hi
  have := hQ.nbr_within hδ (shellE_mem k)
  simpa only [lab_shellE] using this

lemma Realizes.symm (h : Realizes δ x H ν) (hδ : δ ≤ 1 / 20) {i j : Fin N} (hi : i ∈ H)
    (hj : j ∈ H) {k : Fin 6} (e : j = ν i k) : ∃ m, ν j m = i := by
  obtain ⟨Q, hQ⟩ := h.2 j hj
  obtain ⟨Q', hQ'⟩ := h.near hi
  have hij : i ≠ j := by rw [e]; exact (hQ' k).1.symm
  obtain ⟨p, _, hp⟩ := hQ.cover i hij (by
    rw [norm_sub_rev, e]; exact h.dist_nbr hδ hi k)
  exact ⟨lab p, hp⟩

lemma Realizes.exit (h : Realizes δ x H ν) (hδ : δ ≤ 1 / 20) (S : Finset (Fin N)) (hS : S ⊆ H)
    (hne : S.Nonempty) : ∃ i ∈ S, ∃ k, ν i k ∉ S := by
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun i => x i 1) hne
  obtain ⟨Q, hQ⟩ := h.2 i (hS hi)
  obtain ⟨p, _, _, h1, _⟩ := hQ.exists_quadrant hδ (s := 1) (t := 1) (Or.inl rfl) (Or.inl rfl)
  refine ⟨i, hi, lab p, fun hmem => ?_⟩
  have := hmax _ hmem
  rw [one_mul] at h1
  linarith

lemma Realizes.adj_sq (h : Realizes δ x H ν) (hδ : δ ≤ 1 / 20) {i j : Fin N}
    (hA : Adj H ν i j) : |sq (x i) (x j) - 1| ≤ 5 * δ := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  have key : ∀ (u v : Plane) (ε : ℝ), 0 ≤ ε → ε ≤ 2 * δ → (1 - ε) * aLJ ≤ ‖u - v‖ →
      ‖u - v‖ ≤ (1 + ε) * aLJ → |sq u v - 1| ≤ 5 * δ := by
    intro u v ε h0 h1 l1 l2
    have hε : ε ≤ 1 / 10 := by linarith
    have s1 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - ε) ha.le) l1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) l2 2
    rw [mul_pow] at s1 s2
    have t1 : (1 - ε) ^ 2 ≤ sq u v := by
      unfold sq; rw [le_div_iff₀ ha2]; exact s1
    have t2 : sq u v ≤ (1 + ε) ^ 2 := by
      unfold sq; rw [div_le_iff₀ ha2]; exact s2
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg ε]
    · nlinarith [mul_nonneg h0 (show 0 ≤ 1 / 2 - ε by linarith)]
  have spoke : ∀ i ∈ H, ∀ k, |sq (x (ν i k)) (x i) - 1| ≤ 5 * δ := by
    intro i hi k
    obtain ⟨Q, hQ⟩ := h.2 i hi
    have hn := hQ.norm_nbr (shellE_mem k)
    rw [lab_shellE] at hn
    have hδ0 := hQ.delta_nonneg
    exact key _ _ δ hδ0 (by linarith) hn.1 hn.2
  have rim : ∀ i ∈ H, ∀ k, |sq (x (ν i (k + 1))) (x (ν i k)) - 1| ≤ 5 * δ := by
    intro i hi k
    obtain ⟨Q, hQ⟩ := h.near hi
    have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hQ 0).2) ha
    have h1 := (hQ (k + 1)).2
    have h2 := (hQ k).2
    have hn : ‖Q (ev (shellE (k + 1))) - Q (ev (shellE k))‖ = aLJ := by
      rw [← map_sub, Q.norm_map, ← ev_sub]
      exact norm_ev_unit (shellE_succ k)
    have h3 := abs_norm_sub_norm_le (x (ν i (k + 1)) - x (ν i k))
      (Q (ev (shellE (k + 1))) - Q (ev (shellE k)))
    have h4 : ‖x (ν i (k + 1)) - x (ν i k) -
        (Q (ev (shellE (k + 1))) - Q (ev (shellE k)))‖ ≤ 2 * δ * aLJ := by
      have e : x (ν i (k + 1)) - x (ν i k) -
          (Q (ev (shellE (k + 1))) - Q (ev (shellE k))) =
          (x (ν i (k + 1)) - x i - Q (ev (shellE (k + 1)))) -
            (x (ν i k) - x i - Q (ev (shellE k))) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [hn] at h3
    have h5 := abs_le.mp (h3.trans h4)
    exact key _ _ (2 * δ) (by linarith) le_rfl (by linarith [h5.1]) (by linarith [h5.2])
  have sqc : ∀ u v : Plane, sq u v = sq v u := fun u v => by
    unfold sq; rw [norm_sub_rev]
  rcases hA with ⟨hi, k, rfl⟩ | ⟨hj, k, rfl⟩ | ⟨g, hg, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [sqc]; exact spoke i hi k
  · exact spoke j hj k
  · rw [sqc]; exact rim g hg k
  · exact rim g hg k

end Facts

/-! ### Cells -/

noncomputable def cellSet (k : ℤ × ℤ) : Set Plane := {z | cellIdx (aLJ / 2) z = k}

lemma measurable_cellIdx (s : ℝ) : Measurable (cellIdx s) := by
  have c0 : Measurable fun v : Plane => v 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have c1 : Measurable fun v : Plane => v 1 := (PiLp.continuous_apply 2 _ 1).measurable
  exact (Int.measurable_floor.comp (Measurable.div_const c0 s)).prodMk
    (Int.measurable_floor.comp (Measurable.div_const c1 s))

lemma measurableSet_cellSet (k : ℤ × ℤ) : MeasurableSet (cellSet k) :=
  measurable_cellIdx _ (measurableSet_singleton k)

lemma volume_cellSet (k : ℤ × ℤ) : volume (cellSet k) = ENNReal.ofReal ((aLJ / 2) ^ 2) := by
  have ha := aLJ_pos
  set s := aLJ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hcm : MeasurePreserving (fun z : Plane => (z 0, z 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  set R : Set (ℝ × ℝ) := Set.Ico ((k.1 : ℝ) * s) (((k.1 : ℝ) + 1) * s) ×ˢ
    Set.Ico ((k.2 : ℝ) * s) (((k.2 : ℝ) + 1) * s) with hR
  have e : cellSet k = (fun z : Plane => (z 0, z 1)) ⁻¹' R := by
    have key : ∀ (t : ℝ) (m : ℤ), ⌊t / s⌋ = m ↔ t ∈ Set.Ico ((m : ℝ) * s) (((m : ℝ) + 1) * s) := by
      intro t m
      rw [Int.floor_eq_iff, Set.mem_Ico, le_div_iff₀ hs0, div_lt_iff₀ hs0]
    ext z
    change cellIdx (aLJ / 2) z = k ↔ (z 0, z 1) ∈ R
    rw [← hs, cellIdx, hR, Set.mem_prod, Prod.ext_iff]
    exact and_congr (key _ _) (key _ _)
  rw [e, hcm.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1
  ring

/-! ### The volume lemma -/

/-- Factor attached to one step of an elimination order. -/
noncomputable def gF (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N))
    (x : Fin N → Plane) : ℝ≥0∞ :=
  match e.2 with
  | [q, q'] => tri γ τ (x e.1) (x q) (x q')
  | _ => (cellSet (c e.1)).indicator 1 (x e.1)

noncomputable def gS (e : Fin N × List (Fin N)) (x : Fin N → Plane) : ℝ :=
  match e.2 with
  | [q, q'] => (sq (x e.1) (x q) - 1) ^ 2 + (sq (x e.1) (x q') - 1) ^ 2
  | _ => 0

lemma two_of_length {α : Type*} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] :=
  List.length_eq_two.mp h

lemma gF_of_ne (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N)) (x : Fin N → Plane)
    (h : e.2.length ≠ 2) :
    gF c γ τ e x = (cellSet (c e.1)).indicator 1 (x e.1) ∧ gS e x = 0 := by
  obtain ⟨p, A⟩ := e
  unfold gF gS
  match A, h with
  | [], _ => exact ⟨rfl, rfl⟩
  | [_], _ => exact ⟨rfl, rfl⟩
  | _ :: _ :: _ :: _, _ => exact ⟨rfl, rfl⟩
  | [_, _], h => exact absurd rfl h

lemma measurable_gF (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N)) :
    Measurable (gF c γ τ e) := by
  by_cases h : e.2.length = 2
  · obtain ⟨q, q', hq⟩ := two_of_length h
    have : gF c γ τ e = fun x => tri γ τ (x e.1) (x q) (x q') := by
      funext x; unfold gF; rw [hq]
    rw [this]
    exact measurable_tri γ τ (measurable_pi_apply _) (measurable_pi_apply _)
      (measurable_pi_apply _)
  · have : gF c γ τ e = fun x => (cellSet (c e.1)).indicator 1 (x e.1) := by
      funext x; exact (gF_of_ne c γ τ e x h).1
    rw [this]
    exact (measurable_one.indicator (measurableSet_cellSet _)).comp (measurable_pi_apply _)

lemma gF_dep (c : Fin N → ℤ × ℤ) (γ τ : ℝ) (e : Fin N × List (Fin N)) (x y : Fin N → Plane)
    (h1 : x e.1 = y e.1) (h2 : ∀ q ∈ e.2, x q = y q) : gF c γ τ e x = gF c γ τ e y := by
  by_cases h : e.2.length = 2
  · obtain ⟨q, q', hq⟩ := two_of_length h
    unfold gF
    rw [hq]
    change tri γ τ (x e.1) (x q) (x q') = tri γ τ (y e.1) (y q) (y q')
    rw [h1, h2 q (by rw [hq]; simp), h2 q' (by rw [hq]; simp)]
  · rw [(gF_of_ne c γ τ e x h).1, (gF_of_ne c γ τ e y h).1, h1]

lemma Valid.not_mem_anchors {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L) :
    ∀ e ∈ L, e.1 ∉ e.2 := by
  induction hL with
  | nil => simp
  | snoc _ hp hA _ ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · rw [List.mem_singleton] at he
      subst he
      exact fun h => hp (hA _ h)

lemma prod_bound_eq (L : OList N) (c2 c0 : ℝ≥0∞) :
    (L.map fun e => if e.2.length = 2 then c2 else c0).prod =
      c2 ^ (L.countP fun e => e.2.length = 2) * c0 ^ cost L := by
  induction L with
  | nil => simp [cost]
  | cons e L ih =>
    have hc : cost (e :: L) = cost L + (if e.2.length = 2 then 0 else 1) := by
      unfold cost
      rw [List.countP_cons]
      by_cases h : e.2.length = 2 <;> simp [h]
    rw [List.map_cons, List.prod_cons, ih, hc, List.countP_cons]
    by_cases h : e.2.length = 2
    · simp only [h, if_true, decide_true, add_zero, pow_succ]; ring
    · simp only [h, if_false, decide_false, Bool.false_eq_true, add_zero, pow_succ]; ring

lemma measurable_V : Measurable V := by
  unfold V
  exact ((measurable_id.pow_const 12).inv).sub (((measurable_id.pow_const 6).inv).const_mul 2)

lemma measurable_energy (N : ℕ) : Measurable fun x : Fin N → Plane => energy x := by
  unfold energy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact measurable_V.comp ((measurable_pi_apply i).dist (measurable_pi_apply j))

lemma measurable_excess (N : ℕ) : Measurable fun x : Fin N → Plane => excess x :=
  (measurable_energy N).sub_const _

/-- Configurations with coincident particles form a null set. -/
lemma volume_not_injective (N : ℕ) : volume {x : Fin N → Plane | ¬ Function.Injective x} = 0 := by
  have h : {x : Fin N → Plane | ¬ Function.Injective x} ⊆
      ⋃ q : {q : Fin N × Fin N // q.1 ≠ q.2}, {x | x q.1.1 = x q.1.2} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Function.Injective] at hx
    push Not at hx
    obtain ⟨i, j, e, hne⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, e⟩
  refine measure_mono_null h (measure_iUnion_null fun q => ?_)
  obtain ⟨⟨i, j⟩, hij⟩ := q
  set f : (Fin N → Plane) →ₗ[ℝ] Plane :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Plane) j with hf
  have e : {x : Fin N → Plane | x i = x j} = (LinearMap.ker f : Set (Fin N → Plane)) := by
    ext x
    simp [hf, sub_eq_zero]
  rw [e]
  refine Measure.addHaar_submodule volume _ (fun htop => ?_)
  set v : Plane := !₂[1, 0] with hv
  have h1 : (Pi.single i v : Fin N → Plane) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
  have h2 : v = 0 := by
    simpa [hf, Pi.single_eq_of_ne hij.symm] using h1
  have := congrArg (fun w : Plane => w 0) h2
  simp [hv] at this

theorem volume_bound (D : AuxData) (hq : QuadContact D) : ∃ A t0 : ℝ, 0 < A ∧ 0 < t0 ∧
    ∀ t : ℝ, t0 ≤ t → ∀ (N : ℕ) (Λ : Set Plane) (M : Finset (ℤ × ℤ)),
      (∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) →
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), ENNReal.ofReal (Real.exp (-t * excess x)) ≤
        ENNReal.ofReal ((A * M.card / t) ^ N) := by
  classical
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨κ, τq, hκ, hτq, hquad⟩ := hq
  set δ : ℝ := min (1 / 100) (τq / 5) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 20 := (min_le_left _ _).trans (by norm_num)
  set τ : ℝ := 5 * δ with hτd
  have hτ1 : τ ≤ 1 / 20 := by
    have : δ ≤ 1 / 100 := min_le_left _ _
    linarith
  have hττq : τ ≤ τq := by
    have : δ ≤ τq / 5 := min_le_right _ _
    linarith
  obtain ⟨K1, hK1, hnon⟩ := nonhex_le D hδ hδ1
  obtain ⟨Kp, hKp, _, _, hcount⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  set Kb : ℝ := Kp * (1 + (13 / 10 * aLJ) ^ 2) ^ 2 with hKbd
  have hKb : 0 ≤ Kb := by positivity
  set K3 : ℕ := ⌈2 * Kb + 1⌉₊ with hK3
  set α : ℝ := κ / (64 * π) with hαd
  have hα : 0 < α := by positivity
  -- choice of the temperature threshold
  have hlim : ∀ᶠ t : ℝ in atTop, (α * t) ^ K3 * Real.exp (-(t / (2 * K1))) ≤ 1 := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K3 : ℝ) (1 / (2 * K1))
      (by positivity)).const_mul (α ^ K3)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (eventually_le_nhds one_pos), eventually_ge_atTop 0] with t h2 _
    rw [Real.rpow_natCast] at h2
    have e : -(1 / (2 * K1)) * t = -(t / (2 * K1)) := by ring
    rw [e, ← mul_assoc, ← mul_pow] at h2
    exact h2
  obtain ⟨t1, ht1⟩ := (hlim.and (eventually_ge_atTop (1 / α))).exists_forall_of_atTop
  set C0 : ℝ := 2 * 720 * Real.exp 49 with hC0
  have hC00 : 0 < C0 := by positivity
  refine ⟨C0 * (16 * π * aLJ ^ 2 / κ), max t1 1, by positivity,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht N Λ M hM => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
  obtain ⟨hsmall, hbig⟩ := ht1 t ((le_max_left _ _).trans ht)
  have hαt : 1 ≤ α * t := by
    have := mul_le_mul_of_nonneg_left hbig hα.le
    rwa [mul_one_div_cancel hα.ne'] at this
  set γ : ℝ := t * κ / 2 with hγd
  have hγ : 0 < γ := by positivity
  set c2 : ℝ := 8 * π * aLJ ^ 2 / γ with hc2d
  set c0 : ℝ := (aLJ / 2) ^ 2 with hc0d
  have hc2 : 0 < c2 := by positivity
  have hc00 : 0 < c0 := by positivity
  have hratio : c0 = c2 * (α * t) := by
    have := Real.pi_pos
    rw [hc0d, hc2d, hγd, hαd]
    field_simp
    ring
  -- the data
  set cands : (Fin N → M) → Fin N → Finset (Fin N) := fun c i =>
    Finset.univ.filter fun j => (c j).1 ∈
      Finset.Icc ((c i).1.1 - 3) ((c i).1.1 + 3) ×ˢ Finset.Icc ((c i).1.2 - 3) ((c i).1.2 + 3)
    with hcands
  set base : Finset ((Fin N → M) × Finset (Fin N)) :=
    Finset.univ.filter fun cH => Set.InjOn cH.1 cH.2 with hbase
  set fib : (Fin N → M) × Finset (Fin N) → Finset (Fin N → Fin 6 → Fin N) := fun cH =>
    Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin 6 =>
      if i ∈ cH.2 then cands cH.1 i else {i} with hfib
  set T := base.sigma fib with hT
  set S : (Σ _ : (Fin N → M) × Finset (Fin N), Fin N → Fin 6 → Fin N) → Set (Fin N → Plane) :=
    fun d => {x | Function.Injective x ∧ Realizes δ x d.1.2 d.2 ∧
      ∀ i, cellIdx (aLJ / 2) (x i) = (d.1.1 i).1} with hS
  -- number of data
  have hTcard : (T.card : ℝ) ≤ ((M.card : ℝ) * C0) ^ N := by
    have hfibc : ∀ cH ∈ base, ((fib cH).card : ℝ) ≤ (720 * Real.exp 49) ^ N := by
      intro cH hcH
      obtain ⟨c, H⟩ := cH
      have hinj : Set.InjOn c H := (Finset.mem_filter.mp hcH).2
      have hcard : (fib (c, H)).card = ∏ i ∈ H, (cands c i).card ^ 6 := by
        simp only [hfib, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← Finset.prod_subset (Finset.subset_univ H)]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
        · intro i _ hi
          rw [if_neg hi, Finset.card_singleton, one_pow]
      have h49 : ∀ j : Fin N, (H.filter fun i => j ∈ cands c i).card ≤ 49 := by
        intro j
        set B := Finset.Icc ((c j).1.1 - 3) ((c j).1.1 + 3) ×ˢ
          Finset.Icc ((c j).1.2 - 3) ((c j).1.2 + 3) with hB
        have h1 : (H.filter fun i => j ∈ cands c i).card ≤ B.card := by
          refine Finset.card_le_card_of_injOn (fun i => (c i).1) (fun i hi => ?_)
            (fun a ha b hb e => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
              (Subtype.ext e))
          have h2 := (Finset.mem_filter.mp hi).2
          simp only [hcands, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_Icc] at h2
          change (c i).1 ∈ B
          rw [hB, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          omega
        have h3 : B.card = 49 := by
          rw [hB, Finset.card_product, Int.card_Icc, Int.card_Icc]
          have e : ∀ z : ℤ, (z + 3 + 1 - (z - 3)).toNat = 7 := fun z => by omega
          rw [e, e]
        omega
      have hsum : ∑ i ∈ H, (cands c i).card ≤ 49 * N := by
        have e : ∑ i ∈ H, (cands c i).card = ∑ j, (H.filter fun i => j ∈ cands c i).card := by
          have e1 : ∀ i, (cands c i).card = ∑ j, if j ∈ cands c i then 1 else 0 := by
            intro i
            rw [Finset.sum_boole, Finset.filter_univ_mem, Nat.cast_id]
          simp only [e1, Finset.card_filter]
          exact Finset.sum_comm
        rw [e]
        refine (Finset.sum_le_sum fun j _ => h49 j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      have h6 : ∀ m : ℕ, (m : ℝ) ^ 6 ≤ 720 * Real.exp m := by
        intro m
        have h := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) 6
        have e : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [e, div_le_iff₀ (by norm_num : (0:ℝ) < 720), mul_comm] at h
        exact h
      rw [hcard]
      push_cast
      have h7 : ∏ i ∈ H, ((cands c i).card : ℝ) ^ 6 ≤
          ∏ i ∈ H, (720 * Real.exp ((cands c i).card : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h6 _
      refine h7.trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, mul_pow,
        ← Real.exp_nat_mul]
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) ?_) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (by positivity)
      · exact (Finset.card_le_univ H).trans (by rw [Fintype.card_fin])
      · have : ((∑ i ∈ H, (cands c i).card : ℕ) : ℝ) ≤ ((49 * N : ℕ) : ℝ) := by
          exact_mod_cast hsum
        push_cast at this
        linarith
    have hbasec : (base.card : ℝ) ≤ (M.card : ℝ) ^ N * 2 ^ N := by
      have h1 : base.card ≤ Fintype.card ((Fin N → M) × Finset (Fin N)) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_coe,
        Fintype.card_fin] at h1
      exact_mod_cast h1
    have h2 : (T.card : ℝ) = ∑ cH ∈ base, ((fib cH).card : ℝ) := by
      rw [hT, Finset.card_sigma]
      push_cast
      rfl
    rw [h2]
    refine (Finset.sum_le_sum hfibc).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hbasec (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow, ← mul_pow]
    congr 1
    rw [hC0]; ring
  -- one datum
  have hpiece : ∀ d ∈ T, ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-t * excess x)) ≤
      ENNReal.ofReal (c2 ^ N) := by
    rintro ⟨⟨c, H⟩, ν⟩ _
    rcases (S ⟨(c, H), ν⟩).eq_empty_or_nonempty with hempty | ⟨x0, hx0⟩
    · rw [hempty, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
    obtain ⟨hx0i, hx0r, hx0c⟩ := hx0
    set B := Finset.univ \ H with hB
    obtain ⟨L, hL, hall, hcost⟩ := elimination H ν
      (fun i hi k => by
        obtain ⟨_, h⟩ := hx0r.near hi
        exact (h k).1)
      (fun i hi => hx0r.injective hδ1 hi)
      (fun i hi j hj k e => hx0r.symm hδ1 hi hj e)
      (fun S' hS' hne => hx0r.exit hδ1 S' hS' hne)
    have hbd : ((H.filter fun i => ∃ k, ν i k ∉ H).card : ℝ) ≤ Kb * B.card := by
      set F : Fin N → Finset (Fin N) := fun j =>
        Finset.univ.filter fun i => i ∈ H ∧ ‖x0 i - x0 j‖ ≤ 13 / 10 * aLJ with hF
      have hsub : (H.filter fun i => ∃ k, ν i k ∉ H) ⊆ B.biUnion F := by
        intro i hi
        obtain ⟨hiH, k, hk⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_biUnion.mpr ⟨ν i k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiH, ?_⟩
        rw [norm_sub_rev]; exact hx0r.dist_nbr hδ1 hiH k
      have hFc : ∀ j ∈ B, ((F j).card : ℝ) ≤ Kb := by
        intro j _
        refine hcount (F j) x0 (fun k hk l _ hkl => ?_) (x0 j) _ (by positivity)
          (fun k hk => (Finset.mem_filter.mp hk).2.2)
        obtain ⟨Q, hQ⟩ := hx0r.2 k (Finset.mem_filter.mp hk).2.1
        have h1 := hQ.dist_lower hδ1 hkl.symm
        rw [norm_sub_rev] at h1
        have h2 := mul_le_mul_of_nonneg_right hδ1 ha.le
        linarith
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ((H.filter fun i => ∃ k, ν i k ∉ H).card : ℝ) ≤ ∑ j ∈ B, ((F j).card : ℝ) := by
        exact_mod_cast h1
      have h3 := Finset.sum_le_sum hFc
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h3
      exact h2.trans h3
    have hcostB : cost L ≤ K3 * B.card := by
      have h1 : (cost L : ℝ) ≤ (2 * Kb + 1) * B.card := by
        have h2 : (cost L : ℝ) ≤ 2 * ((H.filter fun i => ∃ k, ν i k ∉ H).card : ℝ) + B.card := by
          exact_mod_cast hcost
        linarith
      have h3 := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * Kb + 1))
        (Nat.cast_nonneg (α := ℝ) B.card)
      have h4 := h1.trans h3
      rw [← hK3] at h4
      exact_mod_cast h4
    set cz : Fin N → ℤ × ℤ := fun i => (c i).1 with hcz
    set g := gF cz γ τ with hg
    -- pointwise bound
    have hpt : ∀ x ∈ S ⟨(c, H), ν⟩, ENNReal.ofReal (Real.exp (-t * excess x)) ≤
        ENNReal.ofReal (Real.exp (-(t / (2 * K1) * B.card))) * (L.map fun e => g e x).prod := by
      rintro x ⟨hxi, hxr, hxc⟩
      have hfac : ∀ e ∈ L, g e x = ENNReal.ofReal (Real.exp (-γ * gS e x)) ∧
          κ * gS e x ≤ (if e.2.length = 2 then (e.2.map fun q =>
            if e.1 = q then 0 else V ‖x e.1 - x q‖ - hf D (x e.1 - x q)).sum else 0) := by
        intro e he
        by_cases h2 : e.2.length = 2
        swap
        · obtain ⟨g1, g2⟩ := gF_of_ne cz γ τ e x h2
          rw [hg, g1, g2, if_neg h2]
          refine ⟨?_, by simp⟩
          rw [Set.indicator_of_mem (show x e.1 ∈ cellSet (cz e.1) from hxc e.1)]
          simp
        obtain ⟨p, A⟩ := e
        rcases hL.good _ he with h | ⟨q, h⟩ | ⟨q, q', h, hne, a1, a2, a3⟩
        · simp only at h h2; rw [h] at h2; simp at h2
        · simp only at h h2; rw [h] at h2; simp at h2
        simp only at h h2
        subst h
        have b1 := hxr.adj_sq hδ1 a1
        have b2 := hxr.adj_sq hδ1 a2
        have b3 := hxr.adj_sq hδ1 a3
        have hpq : p ≠ q := fun e => hL.not_mem_anchors _ he (by
          change p ∈ [q, q']; rw [e]; simp)
        have hpq' : p ≠ q' := fun e => hL.not_mem_anchors _ he (by
          change p ∈ [q, q']; rw [e]; simp)
        constructor
        · change tri γ τ (x p) (x q) (x q') = _
          unfold tri
          rw [if_pos ⟨b3, b1, b2⟩]
          rfl
        · have hw : ∀ r, p ≠ r → |sq (x p) (x r) - 1| ≤ τ →
              κ * (sq (x p) (x r) - 1) ^ 2 ≤ V ‖x p - x r‖ - hf D (x p - x r) := by
            intro r _ hr
            have e1 : V ‖x p - x r‖ = W (sq (x p) (x r)) := V_eq_W (by unfold sq; field_simp)
            have e2 : hf D (x p - x r) = D.main.f (sq (x p) (x r)) := rfl
            rw [e1, e2]
            exact hquad _ (hr.trans hττq)
          have w1 := hw q hpq b1
          have w2 := hw q' hpq' b2
          change κ * ((sq (x p) (x q) - 1) ^ 2 + (sq (x p) (x q') - 1) ^ 2) ≤ _
          rw [if_pos (show (p, [q, q']).2.length = 2 from rfl)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            if_neg hpq, if_neg hpq']
          linarith
      have hprod : ∀ l : OList N, (∀ e ∈ l, g e x = ENNReal.ofReal (Real.exp (-γ * gS e x))) →
          (l.map fun e => g e x).prod =
            ENNReal.ofReal (Real.exp (-γ * (l.map fun e => gS e x).sum)) := by
        intro l
        induction l with
        | nil => simp
        | cons e l ih =>
          intro h
          rw [List.map_cons, List.prod_cons, h e (by simp),
            ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')), List.map_cons, List.sum_cons,
            mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hprod L (fun e he => (hfac e he).1), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      -- energy bounds
      set w : Fin N → Fin N → ℝ := fun i j =>
        if i = j then 0 else V ‖x i - x j‖ - hf D (x i - x j) with hw
      have hw0 : ∀ i j, 0 ≤ w i j := by
        intro i j
        simp only [hw]
        split
        · exact le_rfl
        · rename_i h; exact term_nonneg D hxi h
      have hws : ∀ i j, w i j = w j i := by
        intro i j
        simp only [hw]
        by_cases h : i = j
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev, hf_sub_comm]
      have hsle := hL.sum_le w hw0 hws (fun i => by simp [hw])
      have huniv : (placed L).toFinset = Finset.univ := by
        ext i; simp [hall i]
      rw [huniv] at hsle
      have hphi : ∀ i, ∑ j, w i j = phi D x i := by
        intro i
        unfold phi
        rw [← Finset.sum_erase (f := fun j => w i j) Finset.univ (a := i) (by simp [hw])]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [hw]
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      simp only [hphi] at hsle
      have hE := sum_phi_le D x
      have hS2 : κ * (L.map fun e => gS e x).sum ≤ excess x := by
        have h1 : (L.map fun e => κ * gS e x).sum ≤ (L.map fun e =>
            if e.2.length = 2 then (e.2.map (w e.1)).sum else 0).sum :=
          List.sum_le_sum fun e he => (hfac e he).2
        rw [List.sum_map_mul_left] at h1
        linarith
      have hBx : (B.card : ℝ) ≤ K1 * excess x := by
        have h1 := hnon N x hxi
        have e : (Finset.univ.filter fun i => ¬ IsHex δ x i) = B := by
          ext i
          simp only [hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact not_congr (hxr.1 i).symm
        rwa [e] at h1
      have h3 : t / (2 * K1) * B.card ≤ t / 2 * excess x := by
        have := mul_le_mul_of_nonneg_left hBx (show 0 ≤ t / (2 * K1) by positivity)
        have e : t / (2 * K1) * (K1 * excess x) = t / 2 * excess x := by field_simp
        linarith
      have h4 : γ * (L.map fun e => gS e x).sum ≤ t / 2 * excess x := by
        have := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ t / 2 by positivity)
        have e : γ * (L.map fun e => gS e x).sum =
            t / 2 * (κ * (L.map fun e => gS e x).sum) := by rw [hγd]; ring
        linarith
      linarith
    -- integration
    have hgm : ∀ e, Measurable (g e) := fun e => measurable_gF cz γ τ e
    have hPm : Measurable fun x => (L.map fun e => g e x).prod := measurable_prod_list g hgm L
    have hfm : Measurable fun x : Fin N → Plane =>
        ENNReal.ofReal (Real.exp (-t * excess x)) :=
      (Real.measurable_exp.comp ((measurable_excess N).const_mul (-t))).ennreal_ofReal
    have h1 : ∫⁻ x in S ⟨(c, H), ν⟩, ENNReal.ofReal (Real.exp (-t * excess x)) ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(t / (2 * K1) * B.card))) *
          (L.map fun e => g e x).prod := by
      have hmeas := hPm.const_mul (ENNReal.ofReal (Real.exp (-(t / (2 * K1) * B.card))))
      refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (S ⟨(c, H), ν⟩) _)
      exact (ae_restrict_iff (measurableSet_le hfm hmeas)).mpr (ae_of_all _ hpt)
    have h2 := lintegral_prod_le (α := Plane) hL hall g hgm (gF_dep cz γ τ)
      (fun e => if e.2.length = 2 then ENNReal.ofReal c2 else ENNReal.ofReal c0) (by
        intro e he x
        by_cases h2 : e.2.length = 2
        · rw [if_pos h2]
          obtain ⟨q, q', hqq⟩ := two_of_length h2
          have hne : ∀ r ∈ e.2, r ≠ e.1 := fun r hr h => hL.not_mem_anchors e he (h ▸ hr)
          have e1 : ∀ z, g e (Function.update x e.1 z) = tri γ τ z (x q) (x q') := by
            intro z
            rw [hg]; unfold gF; rw [hqq]
            change tri γ τ (Function.update x e.1 z e.1) (Function.update x e.1 z q)
              (Function.update x e.1 z q') = _
            rw [Function.update_self, Function.update_of_ne (hne q (by rw [hqq]; simp)),
              Function.update_of_ne (hne q' (by rw [hqq]; simp))]
          simp only [e1]
          exact lintegral_tri hγ hτ1 _ _
        · rw [if_neg h2]
          have e1 : ∀ z, g e (Function.update x e.1 z) = (cellSet (cz e.1)).indicator 1 z := by
            intro z
            rw [hg, (gF_of_ne cz γ τ e _ h2).1, Function.update_self]
          simp only [e1]
          rw [lintegral_indicator_one (measurableSet_cellSet _), volume_cellSet])
    rw [lintegral_const_mul _ hPm] at h1
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    rw [prod_bound_eq, ← ENNReal.ofReal_pow hc2.le, ← ENNReal.ofReal_pow hc00.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    set n2 := L.countP fun e => e.2.length = 2 with hn2
    have hlen : L.length = N := by
      have h1 : (placed L).toFinset = Finset.univ := by ext i; simp [hall i]
      have h2 := List.toFinset_card_of_nodup hL.nodup
      rw [h1, Finset.card_univ, Fintype.card_fin, placed, List.length_map] at h2
      exact h2.symm
    have hsplit : n2 + cost L = N := by
      have h1 := List.length_eq_countP_add_countP (l := L) (fun e => decide (e.2.length = 2))
      have h2 : cost L = L.countP fun e => decide ¬(decide (e.2.length = 2)) = true := by
        unfold cost
        exact List.countP_congr fun e _ => by simp
      have h3 : n2 = L.countP fun e => decide (e.2.length = 2) := hn2
      omega
    have e1 : c2 ^ n2 * c0 ^ cost L = c2 ^ N * (α * t) ^ cost L := by
      rw [hratio, mul_pow, ← mul_assoc, ← pow_add, hsplit]
    rw [e1]
    have h3 : (α * t) ^ cost L ≤ ((α * t) ^ K3) ^ B.card := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hαt hcostB
    have h4 : Real.exp (-(t / (2 * K1) * B.card)) =
        Real.exp (-(t / (2 * K1))) ^ B.card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h4]
    have h5 : Real.exp (-(t / (2 * K1))) ^ B.card * (c2 ^ N * (α * t) ^ cost L) ≤
        c2 ^ N * ((α * t) ^ K3 * Real.exp (-(t / (2 * K1)))) ^ B.card := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ c2 ^ N * Real.exp (-(t / (2 * K1))) ^ B.card by positivity)
      exact (le_of_eq (by ring)).trans (this.trans (le_of_eq (by ring)))
    refine h5.trans ?_
    have h6 : ((α * t) ^ K3 * Real.exp (-(t / (2 * K1)))) ^ B.card ≤ 1 :=
      pow_le_one₀ (by positivity) hsmall
    exact mul_le_of_le_one_right (by positivity) h6
  -- cover
  have hcover : Set.univ.pi (fun _ : Fin N => Λ) ⊆
      (⋃ d : T, S d.1) ∪ {x | ¬ Function.Injective x} := by
    intro x hx
    by_cases hxi : Function.Injective x
    swap
    · exact Or.inr hxi
    refine Or.inl (Set.mem_iUnion.mpr ?_)
    have hxΛ : ∀ i, x i ∈ Λ := fun i => hx i (Set.mem_univ _)
    set c : Fin N → M := fun i => ⟨cellIdx (aLJ / 2) (x i), hM _ (hxΛ i)⟩ with hc
    set H := Finset.univ.filter fun i => IsHex δ x i with hH
    have hHm : ∀ i, i ∈ H ↔ IsHex δ x i := fun i => by simp [hH]
    have hlab : ∀ i, ∃ ν : Fin 6 → Fin N, (i ∈ H → ∃ Q, HexData δ x i Q (fun p => ν (lab p))) ∧
        (i ∉ H → ν = fun _ => i) := by
      intro i
      by_cases hi : i ∈ H
      · obtain ⟨Q, ν, h⟩ := (hHm i).mp hi
        refine ⟨fun k => ν (shellE k), fun _ => ⟨Q, h.congr fun p hp => ?_⟩, fun h' => absurd hi h'⟩
        change ν p = ν (shellE (lab p))
        rw [shellE_lab p hp]
      · exact ⟨fun _ => i, fun h => absurd h hi, fun _ => rfl⟩
    choose ν hν1 hν2 using hlab
    have hreal : Realizes δ x H ν := ⟨hHm, hν1⟩
    have hcinj : Set.InjOn c H := by
      intro i hi j hj e
      by_contra hne
      obtain ⟨Q, hQ⟩ := hν1 i hi
      have h1 := hQ.dist_lower hδ1 (Ne.symm hne)
      have h2 := norm_sq_lt_of_cellIdx_eq (show 0 < aLJ / 2 by positivity)
        (congrArg Subtype.val e)
      rw [norm_sub_rev] at h2
      have h3 := mul_le_mul_of_nonneg_right hδ1 ha.le
      have h4 := pow_le_pow_left₀ (show 0 ≤ 19 / 20 * aLJ by positivity)
        (show 19 / 20 * aLJ ≤ ‖x j - x i‖ by linarith) 2
      nlinarith
    have hmem : (⟨(c, H), ν⟩ : Σ _ : (Fin N → M) × Finset (Fin N), Fin N → Fin 6 → Fin N) ∈ T := by
      rw [hT, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcinj⟩, ?_⟩
      rw [hfib]
      refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun k => ?_
      dsimp only
      split
      swap
      · rename_i hi
        rw [hν2 i hi]; exact Finset.mem_singleton_self _
      rename_i hi
      have hd := hreal.dist_nbr hδ1 hi k
      have key : ∀ l : Fin 2, ⌊x i l / (aLJ / 2)⌋ - 3 ≤ ⌊x (ν i k) l / (aLJ / 2)⌋ ∧
          ⌊x (ν i k) l / (aLJ / 2)⌋ ≤ ⌊x i l / (aLJ / 2)⌋ + 3 := by
        intro l
        have h1 : |x (ν i k) l - x i l| ≤ 13 / 10 * aLJ := by
          rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
          exact (PiLp.norm_apply_le _ l).trans hd
        have h2 := abs_le.mp h1
        have hs : 0 < aLJ / 2 := by positivity
        have e1 : x (ν i k) l / (aLJ / 2) ≤ x i l / (aLJ / 2) + 3 := by
          rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
          linarith [h2.2]
        have e2 : x i l / (aLJ / 2) - 3 ≤ x (ν i k) l / (aLJ / 2) := by
          rw [div_sub' hs.ne', div_le_div_iff_of_pos_right hs]
          linarith [h2.1]
        constructor
        · have := Int.floor_le_floor e2
          rwa [show x i l / (aLJ / 2) - 3 = x i l / (aLJ / 2) - ((3 : ℤ) : ℝ) by norm_num,
            Int.floor_sub_intCast] at this
        · have := Int.floor_le_floor e1
          rwa [show x i l / (aLJ / 2) + 3 = x i l / (aLJ / 2) + ((3 : ℤ) : ℝ) by norm_num,
            Int.floor_add_intCast] at this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨key 0, key 1⟩
    exact ⟨⟨_, hmem⟩, hxi, hreal, fun i => rfl⟩
  -- conclusion
  have h1 : ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), ENNReal.ofReal (Real.exp (-t * excess x)) ≤
      ∑ d ∈ T, ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-t * excess x)) := by
    refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ (volume_not_injective N), add_zero]
    refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
    rw [tsum_fintype]
    exact Finset.sum_coe_sort T
      (fun d => ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-t * excess x)))
  refine h1.trans ((Finset.sum_le_sum hpiece).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right hTcard (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]
  congr 1
  rw [hc2d, hγd]
  field_simp
  ring

end LJ.Local
