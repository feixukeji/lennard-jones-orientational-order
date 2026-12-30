import Order.CommonDerivative
import Order.DriftCutoff
import Order.PairBulk
import Order.GuardBulk
import Order.WallBulk

/-! The offset expectation in the intrinsic ensemble is the negative
of the vibrational part of the area derivative, up to the defect cost.
The mass is tied to the reference period before taking limits. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

lemma combine_stress {x y z u v a E A B W f : ℝ}
    (lists : |x-a*u| ≤ A*E) (pairs : |y-a*v| ≤ B*E) (walls : |z| ≤ W*E)
    (eq : u+v/2 = f) : |x/6+y/12+z-a/6*f| ≤ (A/6+B/12+W)*E := by
  rw [← eq,abs_le]
  rw [abs_le] at lists pairs walls
  constructor <;> linarith only [lists.1,lists.2,pairs.1,pairs.2,walls.1,walls.2]

set_option maxHeartbeats 2300000 in
theorem dynamic_stress (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ → ℝ, ∀ᶠ a in table w, ∀ r : Run, r.a = a →
    ∀ j, r.Input j → a.Valid → a.normBudget ≤ 1 → r.Spaced j → let l := r.spacing j
    l ∈ interval a.w → l ≤ 1 →
    ∀ {b : Record} {p : Period} {y : b.Space} {C R T : ℝ}
      {G : Net b p y l a.analytic} {n : ℕ} {v : Copies b},
    let F := G.smoothEnergy false a (r.U j) R T v n
    G.bounds false c C F → 0 < C → (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → Buffered a p b y l → r.reference j p →
    p.L ≤ 16*2^n → R ≤ 2^n/(2*l) → ∀ θ : G.Angles, G.balanced θ →
    ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, ∀ P : MassPath (G.lattice F a k (testsAt r j p b y)),
      let scale := areaSlope b p y l a.analytic
      let slope := (Mod.model a L (r.zeroBit j) (a.topBit j) k l).slope / sites L
      |G.offsetMean r j θ n k (probability (P.energy (startMass L))) -
        scale/6*(deriv (site a (r.zeroBit j)) l - slope)| ≤
        B a.deepFactor*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨e,E,he,_,forms⟩ := Mod.complete_forms w
  obtain ⟨A,listEst⟩ := guard_bulk w hc he
  obtain ⟨B,pairEst⟩ := pair_bulk w hc he
  obtain ⟨W,wallEst⟩ := wall_bulk w hc he
  refine ⟨fun u => A u/6+B u/12+W u,?_⟩
  filter_upwards [forms,listEst,pairEst,wallEst,common_derivative w]
    with a form listBound pairBound wallBound formula
  intro r eq j inp val small sp l mem hi b p y C R T G n v F bound hC card pin fixed ok
    ref width big θ bal
  subst a
  obtain ⟨reg,norm,_⟩ := graph_input val inp
  obtain ⟨rad,scale⟩ := list_scale val sp
  have hl : 0 < l := by
    have := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) rad)
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) scale) this.le
  filter_upwards [G.drift_cutoff hl ref (by linarith only [rad]) scale pin fixed width,
    eventually_ge_atTop (r.a.M j),eventually_ge_atTop (8*2^(r.a.topBit j)),
    eventually_ge_atTop 4] with L cut le top large
  intro k P α slope
  have lp : 0 < L := by omega
  let t := startMass L
  have ht : 0 < t := by unfold t startMass; positivity
  let V := offsets (L/4:ℝ)
  let S := Mod.levels r.a L
  let i : Vib.Sites L := (⟨0,lp⟩,⟨0,lp⟩)
  have valid := form _ _ reg norm _ mem L large
  have pairs (s : Vib.Sites L) := pairBound r rfl j inp val mem hi bound hC P ht card pin
    fixed ok ref width big valid le top s θ bal V (by simp [V,offsets_iff])
  have lists (s : Vib.Sites L) := listBound r rfl j inp val mem hi bound hC P ht card pin
    fixed ok ref width big valid le top s θ bal S
  have walls := wallBound r rfl j inp val mem hi bound hC P ht card pin fixed ok ref
    width big valid le top i θ bal
  have slope_eq := formula r rfl val small j inp l mem L large k valid
    (fun s => (lists s).1.add ((pairs s).1.div_const 2)) i
  unfold rootSlope at slope_eq
  rw [integral_add (lists i).1 ((pairs i).1.div_const 2),integral_div] at slope_eq
  have eq₁ := funext fun z => (cut (r.U j) θ z).1
  have eq₂ := funext fun z => (cut (r.U j) θ z).2
  rw [offsetMean,eq₁,eq₂]
  exact combine_stress (lists i).2 (pairs i).2 walls slope_eq

end Orient.Vib.Pinned.Net
