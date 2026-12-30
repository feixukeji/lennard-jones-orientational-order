import LJExp.Pois
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Infinite volume limits

Laws `Q j` on the configurations in the squares `box j` which are consistent and absolutely
continuous with respect to `mQ (box j)` are the marginals of a law on `Config` (`extend`).  The
densities give the transition kernels, and the theorem of Ionescu-Tulcea gives the law, so no
topology on `Config` is needed.

If the laws `P L` are at most `C j • mQ (box j)` in `box j` for large `L`, then there is a law which
is the limit of the `P L` along an ultrafilter on every event in every `box j` (`exists_limit`).
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

/-! ### Squares -/

lemma box_mono {j k : ℕ} (h : j ≤ k) : box j ⊆ box k := by
  intro x hx
  rw [mem_box'] at hx ⊢
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  exact fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

lemma ball_subset_box {r : ℝ} {L : ℕ} (h : r ≤ L) : Metric.closedBall (0 : Plane) r ⊆ box L := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  refine mem_box'.mpr fun i => ?_
  have := abs_le.mp ((abs_coord_le x i).trans (hx.trans h))
  exact ⟨this.1, by linarith [this.2]⟩

/-- The configuration in `box j`. -/
def ib (j : ℕ) (S : Config) : Config := S.inn (box j)

lemma ib_carrier (j : ℕ) (S : Config) : (ib j S).1 = S.1 ∩ box j := Config.inn_carrier S

lemma measurable_ib (j : ℕ) : Measurable (ib j) := Config.measurable_inn (measurableSet_box j)

lemma ib_ib {j k : ℕ} (h : j ≤ k) (S : Config) : ib j (ib k S) = ib j S := by
  apply Config.ext'
  rw [ib_carrier, ib_carrier, ib_carrier, inter_assoc, inter_eq_right.mpr (box_mono h)]

/-- The annuli. -/
def ann (j : ℕ) : Set Plane := box (j + 1) \ box j

lemma measurableSet_ann (j : ℕ) : MeasurableSet (ann j) :=
  (measurableSet_box _).diff (measurableSet_box _)

lemma box_succ (j : ℕ) : box (j + 1) = box j ∪ ann j :=
  (union_diff_cancel (box_mono (Nat.le_succ j))).symm

lemma mQ_box_ne_top (j : ℕ) : mQ (box j) univ ≠ ⊤ := by
  rw [mQ_univ (by rw [volume_box]; exact ENNReal.ofReal_ne_top)]; exact ENNReal.ofReal_ne_top

/-! ### One step -/

/-- The marginal density. -/
noncomputable def mD (h : Config → ℝ≥0∞) (j : ℕ) (S : Config) : ℝ≥0∞ := ∫⁻ T, h (jn S T) ∂mQ (ann j)

lemma measurable_mD {h : Config → ℝ≥0∞} (hh : Measurable h) (j : ℕ) : Measurable (mD h j) :=
  Measurable.lintegral_prod_right' (f := fun q : Config × Config => h (jn q.1 q.2))
    (hh.comp measurable_jn)

open Classical in
/-- The conditional law of the configuration in the annulus. -/
noncomputable def kA (h : Config → ℝ≥0∞) (j : ℕ) (S : Config) : Measure Config :=
  if mD h j S = 0 ∨ mD h j S = ⊤ then Measure.dirac emp
  else (mD h j S)⁻¹ • (mQ (ann j)).withDensity fun T => h (jn S T)

lemma measurable_jn_right (S : Config) : Measurable (jn S) :=
  measurable_jn.comp (measurable_const.prodMk measurable_id)

lemma measurable_kA {h : Config → ℝ≥0∞} (hh : Measurable h) (j : ℕ) : Measurable (kA h j) := by
  classical
  have hD := measurable_mD hh j
  unfold kA
  refine Measurable.ite ((hD (measurableSet_singleton 0)).union (hD (measurableSet_singleton ⊤)))
    measurable_const ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : ∀ S, ((mD h j S)⁻¹ • (mQ (ann j)).withDensity fun T => h (jn S T)) B =
      (mD h j S)⁻¹ * ∫⁻ T, B.indicator (fun T => h (jn S T)) T ∂mQ (ann j) := by
    intro S
    rw [Measure.smul_apply, withDensity_apply _ hB, lintegral_indicator hB, smul_eq_mul]
  simp only [e]
  refine hD.inv.mul ?_
  refine Measurable.lintegral_prod_right'
    (f := fun q : Config × Config => B.indicator (fun T => h (jn q.1 T)) q.2) ?_
  have h1 := (hh.comp measurable_jn).indicator (measurable_snd hB : MeasurableSet
    ((Prod.snd : Config × Config → Config) ⁻¹' B))
  exact h1

lemma kA_prob (h : Config → ℝ≥0∞) (j : ℕ) (S : Config) :
    IsProbabilityMeasure (kA h j S) := by
  classical
  unfold kA
  split_ifs with hc
  · infer_instance
  · rw [not_or] at hc
    refine ⟨?_⟩
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc.1 hc.2

lemma inn_jn_box {j M N : ℕ} {x : Fin M → Plane} {y : Fin N → Plane} (hx : ∀ i, x i ∈ box j)
    (hy : ∀ i, y i ∈ ann j) : ib j (jn (cf x) (cf y)) = cf x := by
  apply Config.ext'
  rw [ib_carrier]
  change (range y ∪ range x) ∩ box j = range x
  ext z
  constructor
  · rintro ⟨⟨i, rfl⟩ | h, h2⟩
    · exact absurd h2 (hy i).2
    · exact h
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inr ⟨i, rfl⟩, hx i⟩

lemma inn_cf {Λ : Set Plane} {N : ℕ} {y : Fin N → Plane} (hy : ∀ i, y i ∈ Λ) :
    (cf y).inn Λ = cf y := by
  apply Config.ext'
  rw [Config.inn_carrier]
  exact inter_eq_left.mpr (range_subset_iff.mpr hy)

/-- The law in `box (j + 1)` from the law in `box j` and the kernel. -/
lemma step {Q : Measure Config} [IsProbabilityMeasure Q] {h : Config → ℝ≥0∞} (hh : Measurable h)
    {j : ℕ} (hQ : Q = (mQ (box (j + 1))).withDensity h) {g : Config → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ U, g U ∂Q = ∫⁻ S, ∫⁻ T, g (jn S (T.inn (ann j))) ∂kA h j S ∂Q.map (ib j) := by
  classical
  have hA := measurableSet_ann j
  have hB := measurableSet_box j
  have hD := measurable_mD hh j
  have hdis : Disjoint (box j) (ann j) := disjoint_sdiff_right
  have hinnA : Measurable fun T : Config => T.inn (ann j) := Config.measurable_inn hA
  have hG2 : Measurable fun q : Config × Config => g (jn q.1 (q.2.inn (ann j))) :=
    hg.comp (measurable_jn.comp (measurable_fst.prodMk (hinnA.comp measurable_snd)))
  let κ : Kernel Config Config := ⟨kA h j, measurable_kA hh j⟩
  have : IsMarkovKernel κ := ⟨fun S => kA_prob h j S⟩
  set G : Config → ℝ≥0∞ := fun S => ∫⁻ T, g (jn S (T.inn (ann j))) ∂kA h j S with hG
  have hGm : Measurable G := Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun S T => g (jn S (T.inn (ann j)))) hG2
  have hint : ∀ {F : Config → ℝ≥0∞}, Measurable F →
      ∫⁻ U, F U ∂Q = ∫⁻ S, ∫⁻ T, h (jn S T) * F (jn S T) ∂mQ (ann j) ∂mQ (box j) := by
    intro F hF
    rw [hQ, lintegral_withDensity_eq_lintegral_mul _ hh hF, box_succ,
      lintegral_mQ_union hB hA hdis (hh.mul hF)]
    rfl
  have hGi : Measurable fun U => G (ib j U) := hGm.comp (measurable_ib j)
  rw [lintegral_map hGm (measurable_ib j), hint hg, hint hGi]
  -- the marginal density is finite
  have hfin : ∀ᵐ S ∂mQ (box j), mD h j S ≠ ⊤ := by
    have h1 := hint (F := fun _ => 1) measurable_const
    rw [lintegral_one, measure_univ] at h1
    simp only [mul_one] at h1
    have h2 : ∫⁻ S, mD h j S ∂mQ (box j) ≠ ⊤ := by
      unfold mD; rw [← h1]; exact ENNReal.one_ne_top
    filter_upwards [ae_lt_top hD h2] with S hS using hS.ne
  have hstep1 : ∫⁻ S, ∫⁻ T, h (jn S T) * G (ib j (jn S T)) ∂mQ (ann j) ∂mQ (box j) =
      ∫⁻ S, mD h j S * G S ∂mQ (box j) := by
    refine lintegral_mQ_congr hB (Measurable.lintegral_prod_right'
      (f := fun q : Config × Config => h (jn q.1 q.2) * G (ib j (jn q.1 q.2)))
      ((hh.comp measurable_jn).mul (hGi.comp measurable_jn)))
      (hD.mul hGm) fun M x _ hx => ?_
    unfold mD
    have hhx : Measurable fun T => h (jn (cf x) T) := hh.comp (measurable_jn_right _)
    have hGx : Measurable fun T => G (ib j (jn (cf x) T)) := hGi.comp (measurable_jn_right _)
    rw [← lintegral_mul_const _ hhx]
    refine lintegral_mQ_congr hA (hhx.mul hGx) (hhx.mul_const _) fun N y _ hy => ?_
    rw [inn_jn_box hx hy]
  rw [hstep1]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with S hS
  have hhS : Measurable fun T => h (jn S T) := hh.comp (measurable_jn_right S)
  have hgS : Measurable fun T => g (jn S T) := hg.comp (measurable_jn_right S)
  have hgS' : Measurable fun T : Config => g (jn S (T.inn (ann j))) :=
    hG2.comp (measurable_const.prodMk measurable_id)
  by_cases h0 : mD h j S = 0
  · rw [h0, zero_mul]
    have h1 : (fun T => h (jn S T)) =ᵐ[mQ (ann j)] 0 := (lintegral_eq_zero_iff hhS).mp h0
    have hhg : Measurable fun T => h (jn S T) * g (jn S T) := hhS.mul hgS
    rw [lintegral_eq_zero_iff hhg]
    filter_upwards [h1] with T hT
    have hT' : h (jn S T) = 0 := hT
    simp only [Pi.zero_apply, hT', zero_mul]
  · have hGS : G S = (mD h j S)⁻¹ * ∫⁻ T, h (jn S T) * g (jn S T) ∂mQ (ann j) := by
      rw [hG]
      simp only [kA]
      rw [if_neg (not_or.mpr ⟨h0, hS⟩), lintegral_smul_measure,
        lintegral_withDensity_eq_lintegral_mul _ hhS hgS', smul_eq_mul]
      congr 1
      refine lintegral_mQ_congr hA (hhS.mul hgS') (hhS.mul hgS) fun N y _ hy => ?_
      simp only [Pi.mul_apply]
      rw [inn_cf hy]
    rw [hGS, ← mul_assoc, ENNReal.mul_inv_cancel h0 hS, one_mul]

/-! ### Gluing -/

/-- The union of the pieces in `box 0` and in the first `n` annuli. -/
def Gl : ℕ → (ℕ → Config) → Config
  | 0, x => ib 0 (x 0)
  | n + 1, x => jn (Gl n x) ((x (n + 1)).inn (ann n))

lemma measurable_Gl (n : ℕ) : Measurable (Gl n) := by
  induction n with
  | zero => exact (measurable_ib 0).comp (measurable_pi_apply 0)
  | succ n ih =>
    exact measurable_jn.comp (ih.prodMk ((Config.measurable_inn (measurableSet_ann n)).comp
      (measurable_pi_apply (n + 1))))

lemma Gl_congr {n : ℕ} {x y : ℕ → Config} (h : ∀ i ≤ n, x i = y i) : Gl n x = Gl n y := by
  induction n with
  | zero => unfold Gl; rw [h 0 le_rfl]
  | succ n ih => unfold Gl; rw [ih fun i hi => h i (by omega), h (n + 1) le_rfl]

lemma Gl_subset (n : ℕ) (x : ℕ → Config) : (Gl n x).1 ⊆ box n := by
  induction n with
  | zero => unfold Gl; rw [ib_carrier]; exact inter_subset_right
  | succ n ih =>
    unfold Gl
    refine union_subset ?_ (ih.trans (box_mono (Nat.le_succ n)))
    rw [Config.inn_carrier]
    exact inter_subset_right.trans diff_subset

lemma ib_Gl_succ (n : ℕ) (x : ℕ → Config) : ib n (Gl (n + 1) x) = Gl n x := by
  apply Config.ext'
  rw [ib_carrier]
  change (((x (n + 1)).inn (ann n)).1 ∪ (Gl n x).1) ∩ box n = (Gl n x).1
  rw [Config.inn_carrier]
  ext z
  constructor
  · rintro ⟨h | h, h2⟩
    · exact absurd h2 h.2.2
    · exact h
  · exact fun h => ⟨Or.inr h, Gl_subset n x h⟩

lemma ib_Gl {L n : ℕ} (h : L ≤ n) (x : ℕ → Config) : ib L (Gl n x) = Gl L x := by
  induction n, h using Nat.le_induction with
  | base =>
    apply Config.ext'
    rw [ib_carrier]
    exact inter_eq_left.mpr (Gl_subset L x)
  | succ n hn ih => rw [← ih, ← ib_Gl_succ n x, ib_ib hn]

lemma mem_Gl_of {L n : ℕ} {x : ℕ → Config} {z : Plane} (hz : z ∈ (Gl n x).1) (hL : z ∈ box L) :
    z ∈ (Gl L x).1 := by
  rcases le_total L n with h | h
  · rw [← ib_Gl h x, ib_carrier]; exact ⟨hz, hL⟩
  · rw [← ib_Gl h x, ib_carrier] at hz; exact hz.1

/-- The union of all pieces. -/
def glue (x : ℕ → Config) : Config :=
  ⟨⋃ n, (Gl n x).1, fun r => by
    obtain ⟨L, hL⟩ := exists_nat_ge r
    refine ((Gl L x).2 r).subset ?_
    rintro z ⟨hz, hr⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact ⟨mem_Gl_of hn (ball_subset_box hL hr), hr⟩⟩

lemma ib_glue (L : ℕ) (x : ℕ → Config) : ib L (glue x) = Gl L x := by
  apply Config.ext'
  rw [ib_carrier]
  ext z
  constructor
  · rintro ⟨hz, hL⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact mem_Gl_of hn hL
  · exact fun h => ⟨mem_iUnion.mpr ⟨L, h⟩, Gl_subset L x h⟩

lemma measurable_glue : Measurable glue := by
  refine Config.measurable_of_meas fun B hB => ?_
  have e : (fun x => (glue x).meas B) = fun x => ⨆ L, (Gl L x).meas B := by
    funext x
    have h1 : B ∩ (glue x).1 = ⋃ L, B ∩ (Gl L x).1 := inter_iUnion _ _
    have hmono : Monotone fun L => B ∩ (Gl L x).1 := by
      intro L n h
      refine inter_subset_inter_right _ fun z hz => ?_
      rw [← ib_Gl h x, ib_carrier] at hz
      exact hz.1
    rw [Config.meas_apply _ hB, h1, hmono.measure_iUnion]
    exact iSup_congr fun L => (Config.meas_apply _ hB).symm
  rw [e]
  exact Measurable.iSup fun L => (Measure.measurable_coe hB).comp
    (Config.measurable_meas.comp (measurable_Gl L))

/-! ### The extension -/

/-- The pieces up to time `n`, extended by the empty configuration. -/
def fillUp (n : ℕ) (y : (i : Finset.Iic n) → Config) : ℕ → Config :=
  fun i => if h : i ∈ Finset.Iic n then y ⟨i, h⟩ else emp

lemma measurable_fillUp (n : ℕ) : Measurable (fillUp n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold fillUp
  by_cases h : i ∈ Finset.Iic n
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

lemma Gl_fillUp (n : ℕ) (x : ℕ → Config) :
    Gl n (fillUp n (Preorder.frestrictLe (π := fun _ => Config) n x)) = Gl n x := by
  refine Gl_congr fun i hi => ?_
  unfold fillUp
  rw [dif_pos (Finset.mem_Iic.mpr hi)]
  rfl

/-- Consistent laws with densities are the marginals of a law on `Config`. -/
theorem extend (Q : ℕ → Measure Config) (hQ : ∀ j, IsProbabilityMeasure (Q j))
    (hc : ∀ j, (Q (j + 1)).map (ib j) = Q j) (hac : ∀ j, Q j ≪ mQ (box j)) :
    ∃ P : Measure Config, IsProbabilityMeasure P ∧ ∀ j, P.map (ib j) = Q j := by
  classical
  have : ∀ j, IsFiniteMeasure (mQ (box j)) := fun j => ⟨(mQ_box_ne_top j).lt_top⟩
  set h : ℕ → Config → ℝ≥0∞ := fun j => (Q (j + 1)).rnDeriv (mQ (box (j + 1))) with hh
  have hhm : ∀ j, Measurable (h j) := fun j => Measure.measurable_rnDeriv _ _
  have hd : ∀ j, Q (j + 1) = (mQ (box (j + 1))).withDensity (h j) := fun j =>
    (Measure.withDensity_rnDeriv_eq _ _ (hac (j + 1))).symm
  let κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → Config) Config := fun n =>
    ⟨fun y => kA (h n) n (Gl n (fillUp n y)),
      (measurable_kA (hhm n) n).comp ((measurable_Gl n).comp (measurable_fillUp n))⟩
  have : ∀ n, IsMarkovKernel (κ n) := fun n => ⟨fun y => kA_prob (h n) n _⟩
  set ρ : Measure (ℕ → Config) := Kernel.trajMeasure (X := fun _ => Config) (Q 0) κ with hρ
  have hρp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have hmain : ∀ n, ρ.map (Gl n) = Q n := by
    intro n
    induction n with
    | zero =>
      have h1 : ρ.map (Preorder.frestrictLe (π := fun _ => Config) 0) =
          (Q 0).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Config)).symm := by
        rw [hρ, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
      have h2 : ρ.map (fun x : ℕ → Config => x 0) = Q 0 := by
        have h3 : (fun x : ℕ → Config => x 0) = (fun y : (i : Finset.Iic 0) → Config =>
          y ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ Preorder.frestrictLe (π := fun _ => Config) 0 := rfl
        have h4 : Measurable fun y : (i : Finset.Iic 0) → Config =>
          y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := measurable_pi_apply _
        rw [h3, ← Measure.map_map h4 (Preorder.measurable_frestrictLe 0), h1,
          Measure.map_map h4 (MeasurableEquiv.measurable _)]
        exact Measure.map_id
      have h5 : Gl 0 = ib 0 ∘ fun x : ℕ → Config => x 0 := rfl
      rw [h5, ← Measure.map_map (measurable_ib 0) (measurable_pi_apply 0), h2, ← hc 0,
        Measure.map_map (measurable_ib 0) (measurable_ib 0)]
      congr 1
      exact funext fun S => ib_ib le_rfl S
    | succ n ih =>
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      have hF : Measurable fun q : ((i : Finset.Iic n) → Config) × Config =>
          g (jn (Gl n (fillUp n q.1)) (q.2.inn (ann n))) :=
        hg.comp (measurable_jn.comp ((((measurable_Gl n).comp (measurable_fillUp n)).comp
          measurable_fst).prodMk ((Config.measurable_inn (measurableSet_ann n)).comp measurable_snd)))
      have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => Config) (κ := κ) (μ₀ := Q 0) (a := n)
      rw [← hρ] at h1
      have hpair : Measurable fun x : ℕ → Config =>
          (Preorder.frestrictLe (π := fun _ => Config) n x, x (n + 1)) :=
        (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
      set K : Config → ℝ≥0∞ := fun S => ∫⁻ T, g (jn S (T.inn (ann n))) ∂kA (h n) n S with hK
      have hG2 : Measurable fun q : Config × Config => g (jn q.1 (q.2.inn (ann n))) :=
        hg.comp (measurable_jn.comp (measurable_fst.prodMk
          ((Config.measurable_inn (measurableSet_ann n)).comp measurable_snd)))
      let κ' : Kernel Config Config := ⟨kA (h n) n, measurable_kA (hhm n) n⟩
      have : IsMarkovKernel κ' := ⟨fun S => kA_prob (h n) n S⟩
      have hKm : Measurable K := Measurable.lintegral_kernel_prod_right (κ := κ')
        (f := fun S T => g (jn S (T.inn (ann n)))) hG2
      calc ∫⁻ U, g U ∂ρ.map (Gl (n + 1)) = ∫⁻ x, g (Gl (n + 1) x) ∂ρ :=
            lintegral_map hg (measurable_Gl (n + 1))
        _ = ∫⁻ q, g (jn (Gl n (fillUp n q.1)) (q.2.inn (ann n)))
              ∂ρ.map (fun x : ℕ → Config =>
                (Preorder.frestrictLe (π := fun _ => Config) n x, x (n + 1))) := by
            rw [lintegral_map hF hpair]
            refine lintegral_congr fun x => ?_
            simp only
            rw [Gl_fillUp]
            rfl
        _ = ∫⁻ y, K (Gl n (fillUp n y)) ∂ρ.map (Preorder.frestrictLe (π := fun _ => Config) n) := by
            rw [← h1, Measure.lintegral_compProd hF]
            rfl
        _ = ∫⁻ x, K (Gl n x) ∂ρ := by
            have hKf : Measurable fun y : (i : Finset.Iic n) → Config => K (Gl n (fillUp n y)) :=
              hKm.comp ((measurable_Gl n).comp (measurable_fillUp n))
            rw [lintegral_map hKf (Preorder.measurable_frestrictLe n)]
            refine lintegral_congr fun x => ?_
            rw [Gl_fillUp]
        _ = ∫⁻ S, K S ∂Q n := by rw [← ih, lintegral_map hKm (measurable_Gl n)]
        _ = ∫⁻ U, g U ∂Q (n + 1) := by
            have := hQ (n + 1)
            rw [step (hhm n) (hd n) hg, hc n]
  refine ⟨ρ.map glue, ⟨by rw [Measure.map_apply measurable_glue MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, fun j => ?_⟩
  rw [Measure.map_map (measurable_ib j) measurable_glue, ← hmain j]
  congr 1
  exact funext fun x => ib_glue j x

/-! ### Limits along an ultrafilter -/

/-- A dominated sequence of laws has a limit on the local events. -/
theorem exists_limit (P : ℕ → Measure Config) (hP : ∀ L, IsProbabilityMeasure (P L))
    (hdom : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ L, j ≤ L → ∀ A : Set Config, MeasurableSet A →
      P L (ib j ⁻¹' A) ≤ ENNReal.ofReal C * mQ (box j) A) :
    ∃ (P' : Measure Config) (U : Ultrafilter ℕ), IsProbabilityMeasure P' ∧ (U : Filter ℕ) ≤ atTop ∧
      ∀ (j : ℕ) (A : Set Config), MeasurableSet A →
        Tendsto (fun L => P L (ib j ⁻¹' A)) U (𝓝 (P' (ib j ⁻¹' A))) := by
  classical
  have hUtop : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set U : Ultrafilter ℕ := hyperfilter ℕ with hU
  have hlim : ∀ (j : ℕ) (A : Set Config), ∃ q : ℝ≥0∞,
      Tendsto (fun L => P L (ib j ⁻¹' A)) U (𝓝 q) := by
    intro j A
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun L => P L (ib j ⁻¹' A))
      (by simp)
    exact ⟨q, hq⟩
  choose q hq using hlim
  have hq1 : ∀ j A, q j A ≤ 1 := fun j A =>
    le_of_tendsto (hq j A) (Eventually.of_forall fun L => prob_le_one)
  have hqt : ∀ j A, q j A ≠ ⊤ := fun j A => ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 j A)
  have hqdom : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ A : Set Config, MeasurableSet A →
      q j A ≤ ENNReal.ofReal C * mQ (box j) A := by
    intro j
    obtain ⟨C, hC, h⟩ := hdom j
    refine ⟨C, hC, fun A hA => le_of_tendsto (hq j A) ?_⟩
    filter_upwards [hUtop (eventually_ge_atTop j)] with L hL using h L hL A hA
  have hempty : ∀ j, q j ∅ = 0 := fun j => by
    refine tendsto_nhds_unique (hq j ∅) ?_
    simp only [preimage_empty, measure_empty]
    exact tendsto_const_nhds
  have hunion : ∀ j (A : ℕ → Set Config), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → q j (⋃ i, A i) = ∑' i, q j (A i) := by
    intro j A hA hdis
    obtain ⟨C, hC, h⟩ := hdom j
    have hAp : ∀ i, MeasurableSet (ib j ⁻¹' A i) := fun i => measurable_ib j (hA i)
    have hdp : Pairwise (Function.onFun Disjoint fun i => ib j ⁻¹' A i) := fun a b hab =>
      (hdis hab).preimage _
    have hsum : ∑' i, ENNReal.ofReal C * mQ (box j) (A i) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis hA]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (mQ_box_ne_top j) (measure_mono (subset_univ _)))
    have hbt : ∀ i, ENNReal.ofReal C * mQ (box j) (A i) ≠ ⊤ := fun i =>
      ne_top_of_le_ne_top hsum
        (ENNReal.le_tsum (f := fun i => ENNReal.ofReal C * mQ (box j) (A i)) i)
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := (U : Filter ℕ))
      (f := fun L i => (P L (ib j ⁻¹' A i)).toReal) (g := fun i => (q j (A i)).toReal)
      (bound := fun i => (ENNReal.ofReal C * mQ (box j) (A i)).toReal)
      (ENNReal.summable_toReal hsum)
      (fun i => (ENNReal.tendsto_toReal (hqt j (A i))).comp (hq j (A i))) (by
        filter_upwards [hUtop (eventually_ge_atTop j)] with L hL i
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono (hbt i) (h L hL (A i) (hA i)))
    have h2 : ∀ L, ∑' i, (P L (ib j ⁻¹' A i)).toReal = (P L (ib j ⁻¹' ⋃ i, A i)).toReal := by
      intro L
      rw [preimage_iUnion, measure_iUnion hdp hAp, ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
    simp only [h2] at h1
    have h3 := (ENNReal.tendsto_toReal (hqt j (⋃ i, A i))).comp (hq j (⋃ i, A i))
    have h4 := tendsto_nhds_unique h3 h1
    have hqs : ∑' i, q j (A i) ≠ ⊤ := by
      obtain ⟨C', hC', h'⟩ := hqdom j
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i => h' (A i) (hA i))
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis hA]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (mQ_box_ne_top j) (measure_mono (subset_univ _)))
    rw [← ENNReal.tsum_toReal_eq fun i => hqt j (A i)] at h4
    exact (ENNReal.toReal_eq_toReal_iff' (hqt j _) hqs).mp h4
  set Q : ℕ → Measure Config := fun j => Measure.ofMeasurable (fun A _ => q j A) (hempty j)
    (fun A hA hdis => hunion j A hA hdis) with hQdef
  have hQa : ∀ j A, MeasurableSet A → Q j A = q j A := fun j A hA => Measure.ofMeasurable_apply A hA
  have hQp : ∀ j, IsProbabilityMeasure (Q j) := by
    refine fun j => ⟨?_⟩
    rw [hQa j univ MeasurableSet.univ]
    refine tendsto_nhds_unique (hq j univ) ?_
    simp only [preimage_univ, measure_univ]
    exact tendsto_const_nhds
  have hQc : ∀ j, (Q (j + 1)).map (ib j) = Q j := by
    intro j
    ext A hA
    rw [Measure.map_apply (measurable_ib j) hA, hQa _ _ (measurable_ib j hA), hQa _ _ hA]
    refine tendsto_nhds_unique (hq (j + 1) (ib j ⁻¹' A)) ?_
    have e : ib (j + 1) ⁻¹' (ib j ⁻¹' A) = ib j ⁻¹' A := by
      ext S; simp only [mem_preimage, ib_ib (Nat.le_succ j)]
    rw [e]
    exact hq j A
  have hQac : ∀ j, Q j ≪ mQ (box j) := by
    intro j
    obtain ⟨C, hC, h⟩ := hqdom j
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 := h A hA
    rw [h0, mul_zero] at h1
    rw [hQa j A hA]
    exact le_zero_iff.mp h1
  obtain ⟨P', hP', hm⟩ := extend Q hQp hQc hQac
  refine ⟨P', U, hP', hUtop, fun j A hA => ?_⟩
  rw [← Measure.map_apply (measurable_ib j) hA, hm j, hQa j A hA]
  exact hq j A

/-- Fatou's lemma for setwise convergence. -/
theorem lintegral_le_liminf {P : ℕ → Measure Config} {P' : Measure Config} {U : Filter ℕ} [U.NeBot]
    {j : ℕ} (h : ∀ A : Set Config, MeasurableSet A →
      Tendsto (fun L => P L (ib j ⁻¹' A)) U (𝓝 (P' (ib j ⁻¹' A))))
    {g : Config → ℝ≥0∞} (hg : Measurable g) {b : ℝ≥0∞}
    (hb : ∀ᶠ L in U, ∫⁻ S, g (ib j S) ∂P L ≤ b) : ∫⁻ S, g (ib j S) ∂P' ≤ b := by
  rw [← lintegral_map hg (measurable_ib j), lintegral_eq_nnreal]
  refine iSup₂_le fun φ hφ => ?_
  have h1 : Tendsto (fun L => (φ.map (↑) : SimpleFunc Config ℝ≥0∞).lintegral ((P L).map (ib j))) U
      (𝓝 ((φ.map (↑) : SimpleFunc Config ℝ≥0∞).lintegral (P'.map (ib j)))) := by
    unfold SimpleFunc.lintegral
    refine tendsto_finset_sum _ fun y hy => ?_
    have hm : ∀ ν : Measure Config, ν.map (ib j) ((φ.map (↑) : SimpleFunc Config ℝ≥0∞) ⁻¹' {y}) =
        ν (ib j ⁻¹' ((φ.map (↑) : SimpleFunc Config ℝ≥0∞) ⁻¹' {y})) := fun ν =>
      Measure.map_apply (measurable_ib j) (SimpleFunc.measurableSet_fiber _ _)
    simp only [hm]
    refine ENNReal.Tendsto.const_mul (h _ (SimpleFunc.measurableSet_fiber _ _)) (Or.inr ?_)
    obtain ⟨c, hc⟩ := SimpleFunc.mem_range.mp hy
    rw [← hc]
    exact ENNReal.coe_ne_top
  refine le_of_tendsto h1 ?_
  filter_upwards [hb] with L hL
  refine le_trans ?_ hL
  rw [← lintegral_map hg (measurable_ib j), ← SimpleFunc.lintegral_eq_lintegral]
  exact lintegral_mono fun S => hφ S

end LJ.Exp
