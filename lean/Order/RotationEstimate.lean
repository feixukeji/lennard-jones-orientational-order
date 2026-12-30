import Order.PairRotation
import Order.ListRotation
import Order.WallRotation

/-! The first-order work of the changes of frame, (C.9). The random
field and the gradients acting on it are evaluated at the same sample. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def offsetWalls (a : Params) (θ : G.Angles) (n : ℕ) {m : ℕ} (I : Finset (TestIndex b m))
    (z : InputVec b) := ∑ i ∈ I, G.wallOffset a θ n i z

def offsetMean (r : Run) (j : ℕ) (θ : G.Angles) (n k : ℕ) (μ : Measure (InputVec b)) :=
  (∫ z, G.offsetLists r.a (r.U j) θ (n+1) z ∂μ)/6 +
    (∫ z, G.offsetPairs r.a θ (pairDomain l n) z ∂μ)/12 +
    ∫ z, G.offsetWalls r.a θ k (testsAt r j p b y) z ∂μ

lemma split_integral {d : ℕ} {μ : Measure (Vec d)} {F H L : Vec d → ℝ}
    (h : Integrable F μ) (g : Integrable L μ) (e : ∀ z, F z = H z+L z) :
    Integrable H μ ∧ (∫ z, F z ∂μ) = (∫ z, H z ∂μ)+(∫ z, L z ∂μ) := by
  have eq : H = F-L := funext fun z => by rw [Pi.sub_apply,e,add_sub_cancel_right]
  have int : Integrable H μ := eq.symm ▸ h.sub g
  exact ⟨int,by rw [funext e,integral_add int g]⟩

set_option maxHeartbeats 1900000 in
theorem rotation_estimate (w : Window) (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j, r.Input j → a.Valid → 0 < a.β →
      let l := r.spacing j
      l ∈ interval a.w → l ≤ 1 → ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ}
      (G : Net b p y l a.analytic), l ≤ p.L → p.L = a.M j*l → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → separated p a.η (b.placed p y) →
      b.K = univ.image (fun i => p.wrap (b.pin i)) → b.K.Nonempty →
      ∀ T ≥ (1:ℝ), ∀ (n : ℕ) (v : Copies b), p.L ≤ 16*2^n → R ≤ 2^n/(2*l) →
      let F := G.smoothEnergy false a (r.U j) R T v n
      let I := testsAt r j p b y
      G.bounds false c C F → 0 < C → ∀ k : ℕ,
      ∀ P : MassPath (G.lattice F a k I), 0 < t → ∀ θ : G.Angles,
      let μ := probability (P.energy t)
      Integrable (G.offsetLists a (r.U j) θ (n+1)) μ ∧
      Integrable (G.offsetPairs a θ (pairDomain l n)) μ ∧
      Integrable (G.offsetWalls a θ k I) μ ∧
      |G.firstOrder r j θ R n k μ - G.offsetMean r j θ n k μ| ≤
        K*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨B,hb,lists⟩ := list_rotation w hc
  obtain ⟨D,hd,pairs⟩ := pair_rotation w hc
  obtain ⟨W,hw,walls⟩ := wall_rotation w hc
  obtain ⟨_,_,motion⟩ := smooth_motion w R hc
  obtain ⟨_,_,wall⟩ := wall_motion w hc
  refine ⟨B/6+D/12+W,by positivity,?_⟩
  filter_upwards [lists,pairs,walls,motion,wall,half_margin w,Mod.pair_regular w (base_pos w)]
    with a listBound pairBound wallBound integrals fees half pairReg
  intro r eq j inp val hβ l mem hi b p y C t G low hp ok card sep fixed pin T hT n v width big F I
    bound hC k P ht θ μ
  subst a
  obtain ⟨reg,norm,_⟩ := graph_input val inp
  have mar := half.2.2 l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have bpos : 0 < r.a.b := val.2.2.2.2.2.2.2.1
  have nz : 0 ∉ pairDomain l n := by simp [pairDomain,offsets_iff]
  have regular (i) (h : i ∈ pairDomain l n) := pairReg (triPoint l i) (by
    have base : baseLength w ≤ l/2 := base_le (half.1 ▸ mem)
    exact (base.trans (half_le_self hl.le)).trans (Mod.tri_le (ne_of_mem_of_not_mem h nz) l))
  obtain ⟨intL,intP,_⟩ := integrals l mem G reg norm hi low ok card sep fixed pin T hT n v
    width big bound hC P ht θ
  obtain ⟨_,intW,_⟩ := fees r rfl j hl hi bpos hβ low card ok pin fixed bound hC P ht θ ∅
    (empty_subset I)
  obtain ⟨il,pl⟩ := listBound l mem G hi low hp reg norm ok card fixed pin bound hC P ht θ (n+1)
  obtain ⟨ip,pp⟩ := pairBound l mem G hi low hp ok card fixed pin bound hC P ht θ _ nz
  obtain ⟨iw,pw⟩ := wallBound r rfl j bpos hl hi G low hp ok card fixed pin bound hC P ht θ
  obtain ⟨x,ex⟩ := split_integral intL il (G.list_split_drift mar reg θ (n+1))
  obtain ⟨z,ez⟩ := split_integral intP ip (G.pair_split_drift hl pin fixed θ R regular)
  obtain ⟨y,ey⟩ := split_integral (H := G.offsetWalls r.a θ k I) intW iw
    (G.wall_split_drift r.a θ k I)
  refine ⟨x,z,y,?_⟩
  rw [firstOrder,smoothLinear,offsetMean,ex,ez,ey]
  rw [abs_le] at pl pp pw ⊢
  constructor <;> linarith only [pl.1,pl.2,pp.1,pp.2,pw.1,pw.2]

end Orient.Vib.Pinned.Net
