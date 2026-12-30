import Order.LawTransfer

/-! From a local response to the bulk area derivative. The radius, the
threshold for the depth, the coefficient and its moment majorant are
specified separately for each application. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

def chartCharge (A : ℝ) := 5000+12*(6*(1+A)^2)

lemma chartCharge_pos (A : ℝ) : 0 < chartCharge A := by unfold chartCharge; positivity

lemma patch_size (d : ℕ) (h : Patch) :
    ∃ M ≥ (0:ℝ), ∀ v, hex v ≤ d → ‖h v‖ ≤ M :=
  ⟨∑ v ∈ ball d, ‖h v‖,sum_nonneg fun _ _ => norm_nonneg _,fun _ hv =>
    single_le_sum (f := fun w => ‖h w‖) (fun _ _ => norm_nonneg _) (Rec.Fibre.in_ball.mpr hv)⟩

set_option maxHeartbeats 3000000 in
theorem bulk_transfer (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ K : ℝ → ℝ, (∀ u ≥ 0, 0 < K u) ∧ ∀ᶠ a in table w, ∀ r : Run, r.a = a →
    ∀ j, r.Input j → a.Valid → let l := r.spacing j
    l ∈ interval a.w → l ≤ 1 →
    ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y l a.analytic} {k n : ℕ} {v : Copies b},
    G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
    ∀ P : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
      (testsAt r j p b y)), 0 < t → (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → Buffered a p b y l → r.reference j p →
    p.L ≤ 16*2^n → R ≤ 2^n/(2*l) → ∀ {L : ℕ} {C' : ℝ},
    Mod.Valid a (r.U j) l e C' L → a.M j ≤ L → 8*2^(r.a.topBit j) ≤ L →
    ∀ i : Vib.Sites L, ∀ θ : G.Angles, G.balanced θ →
    ∀ (I : Finset G.Sites), I ⊆ G.activeSpokes →
    ∀ (d : ℕ) (H A W M : ℝ), 1 ≤ H → (d:ℝ) ≤ 4*H → 0 ≤ A → 0 ≤ W → 1 ≤ M →
    (∀ s, A*H ≤ G.distance s → s ∈ I) →
    let μ := probability (P.energy t)
    let ν := Mod.measure (regularBase a (r.U j) (r.a.topBit j) l k (M := L)) t
    ∀ (F : Patch → Patch → ℝ) (V : Patch → ℝ),
    (∀ q : Patch, q 0 = 0 → ∃ f : Patch →ₗ[ℝ] ℝ, ∀ h : Patch, h 0 = 0 → F h q = f h) →
    (∀ {m : ℕ} (Q : Vec m → Patch), (∀ z, Q z 0 = 0) →
      (∀ u, ContDiff ℝ 6 (fun z => Q z u)) → ∀ h : Patch, h 0 = 0 →
        Continuous (fun z => F h (Q z))) →
    (∀ h : Patch, h 0 = 0 → ∀ D ≥ (0:ℝ), (∀ u, hex u ≤ d → ‖h u‖ ≤ D) →
      ∀ q : Patch, q 0 = 0 → |F h q| ≤ W*D*V q ∧
        ∀ q' : Patch, q' 0 = 0 → ∀ g ≥ (0:ℝ), (∀ u, hex u ≤ d → ‖q u-q' u‖^2 ≤ g) →
          |F h q-F h q'| ≤ W*(D^2*(V q+V q')+g)) →
    (∀ s ∈ I, Budget μ (fun z => V (G.naturalRead s z)) M) →
    (∀ i : Vib.Sites L, Budget ν (fun z => V (torusPatch i z)) M) →
    let graph := fun z => ∑ s ∈ I, F (G.chartError θ s) (G.naturalRead s z)
    let bulk := fun z => F pt (torusPatch i z)
    Integrable graph μ ∧ Integrable bulk ν ∧
    |(∫ z, graph z ∂μ) - areaSlope b p y l a.analytic*(∫ z, bulk z ∂ν)| ≤
      2*W*M*((∑ s ∈ I, G.patchBill θ s d) +
        (K a.deepFactor + chartCharge A)*H^3*(G.rotationCost θ + b.depth p l y)) := by
  obtain ⟨K,hK,compare⟩ := compare_layer w hc he
  refine ⟨K,hK,?_⟩
  filter_upwards [compare,analytic_range w,deep_range w] with a est small ge
  intro r eq j inp val l mem hi b p y C t R T G k n v bound hC P ht card pin fixed ok ref
    width big L C' valid le top i θ bal I active d H A W M hH len ha hw hm deep μ ν
    F V linear sm price left right graph bulk
  subst a
  have hl : 0 < l := by linarith only [valid.margin.eta,valid.margin.gap]
  have hp := zero_lt_one.trans_le hH
  have mp := zero_lt_one.trans_le hm
  let B := G.rotationCost θ+b.depth p l y
  have rn := G.rotationCost_nn θ
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have bn : 0 ≤ B := add_nonneg rn dn
  let Y (s) := G.patchBill θ s d
  have yn (s) : 0 ≤ Y s := G.patchBill_nn ..
  let h := G.chartError θ
  have size (s u) (hu : hex u ≤ d) : ‖h s u‖ ≤ √(Y s) :=
    le_sqrt_of_sq_le (G.patch_offset θ s hu)
  let X (s) (z) := F (h s) (G.naturalRead s z)
  let Z (i : Vib.Sites L) (u : Patch) (z) := F u (torusPatch i z)
  have graphCost (s) (hs : s ∈ I) : Integrable (X s) μ ∧
      |∫ z, X s z ∂μ| ≤ W*√(Y s)*M := by
    have ct := sm (G.naturalRead s) (G.natural_zero s) (fun u => (G.sampleMap false s u).contDiff)
      (h s) (G.chartError_zero ..)
    exact law_estimate hw (sqrt_nonneg _) (left s hs) ct.aestronglyMeasurable fun z =>
      (price _ (G.chartError_zero ..) _ (sqrt_nonneg _) (size s) _ (G.natural_zero s z)).1
  have refCost (i : Vib.Sites L) (u : Patch) (hu : u 0 = 0) (D : ℝ) (hd : 0 ≤ D)
      (sz : ∀ v, hex v ≤ d → ‖u v‖ ≤ D) :
      Integrable (Z i u) ν ∧ |∫ z, Z i u z ∂ν| ≤ W*D*M :=
    law_estimate hw hd (right i) (sm _ (torus_zero i) (torus_smooth i) u hu).aestronglyMeasurable
      (fun z => (price _ hu _ hd sz _ (torus_zero i z)).1)
  have int (u : Patch) (hu : u 0 = 0) : Integrable (Z i u) ν := by
    obtain ⟨D,hd,sz⟩ := patch_size d u
    exact (refCost i _ hu D hd sz).1
  have gi (s) (hs : s ∈ I) := (graphCost s hs).1
  refine ⟨integrable_finsetSum I gi,int pt (triPoint_zero _),?_⟩
  let Δ (s : G.Sites) := (∫ z, X s z ∂μ) - ∫ z, Z i (h s) z ∂ν
  have cmp : |∑ s ∈ I, Δ s| ≤
      2*W*M*((∑ s ∈ I, Y s)+K r.a.deepFactor*H^3*b.depth p l y) := by
    refine est r rfl j inp val mem bound hC P ht card pin fixed ref width big valid le top
      I active d H _ hH len (by positivity) Δ Y ?_ ?_
    · exact fun s hs => two_prices hw hm (yn s) hH (graphCost s hs).2
        (refCost i (h s) (G.chartError_zero ..) _ (sqrt_nonneg _) (size s)).2
    intro s hs i' J hj g hg gn gap
    have same : (∫ z, Z i (h s) z ∂ν) = ∫ z, Z i' (h s) z ∂ν :=
      Mod.mean_translation valid ht (r.a.topBit j) k i i' (F (h s))
    rw [show Δ s = _ from congrArg (fun u => (∫ z, X s z ∂μ)-u) same]
    have h' := refCost i' (h s) (G.chartError_zero ..) _ (sqrt_nonneg _) (size s)
    refine law_transfer (yn s) hm hw hj (gi s hs) h'.1 hg gn (left s hs) (right i') ?_
    intro z
    have step := (price (h s) (G.chartError_zero ..) _ (sqrt_nonneg _) (size s)
      _ (G.natural_zero s z.1)).2 _ (torus_zero i' z.2) (g z) (gn z) (gap z)
    rw [sq_sqrt (yn s)] at step
    exact step
  have lost : (Iᶜ.card:ℝ) ≤ 6*(1+A)^2*H^2*b.depth p l y := by
    refine (G.deep_count hl pin (by positivity) I deep).trans ?_
    rw [mul_assoc 6 _ (H^2),← mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hH]) 2) (by norm_num)) dn
  let E := chartCharge A*H^3*B
  have ep : 0 ≤ E := mul_nonneg (mul_nonneg (chartCharge_pos A).le (by positivity)) bn
  let α := areaSlope b p y l r.a.analytic
  have step (u) (hu : hex u ≤ d) : ‖(∑ s ∈ I, h s u) - α • pt u‖ ≤ E :=
    G.bulk_offset hl hi small.1 small.2 ok card fixed pin bal (by positivity) hH I lost
      ((Nat.cast_le.mpr hu).trans len)
  have shift := project_mean (μ := ν) (H := E) (W := W*M)
    (f := fun z u => Z i u z) d (fun z => linear _ (torus_zero i z)) int
    (fun u hu sz => (refCost i _ hu E ep sz).2.trans_eq (by ring))
    I h (G.chartError_zero θ) α step
  change |(∫ z, ∑ s ∈ I, X s z ∂μ) - α*(∫ z, Z i pt z ∂ν)| ≤ _
  rw [integral_finsetSum I gi]
  unfold Δ at cmp
  rw [sum_sub_distrib] at cmp
  refine (abs_sub_le _ _ _).trans ((add_le_add cmp shift).trans ?_)
  have kp := hK r.a.deepFactor (by linarith only [ge])
  have extra := show 0 ≤ 2*W*M*K r.a.deepFactor*H^3*G.rotationCost θ by positivity
  have more := show 0 ≤ W*M*E by positivity
  unfold E B at more ⊢
  unfold Y
  linarith only [extra,more]

end Orient.Vib.Pinned.Net
