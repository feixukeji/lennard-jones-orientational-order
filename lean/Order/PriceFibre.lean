import Order.FaceMultiplicity
import Orient.Rec.Absorb
import Orient.Rec.Increment

/-! Absorbing the discrete costs of one fibre. The estimate in
`price` is used at the conditional mean, including at zero free count. -/
noncomputable section
open LJ Real Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def nClean (r : Run) (j : ℕ) (p : Period) (X : Cloud) (N : ℕ → Finset Plane) :=
  ∑ i ∈ Finset.range j, ((clean r j p X N i).card:ℝ)

def rareLog (r : Run) (j : ℕ) :=
  r.pressure j - r.a.c₀*r.a.β - r.a.c₂*r.a.β*(j+1)

def testReserve (r : Run) (j : ℕ) (p : Period) (X : Cloud) (N : ℕ → Finset Plane)
    (Y : Cloud) (m : ℕ) :=
  r.a.β*r.a.geometryBound⁻¹/4*lossAt r j p Y -
    4*r.a.c₂*r.a.β*nClean r j p X N - r.a.C*m

variable {r : Run} {j : ℕ} {B : Book} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}

private lemma bill_loss (r : Run) (j : ℕ) (p : Period) (Y : Cloud) :
    0 ≤ deviation p (r.spacing j) r.a.analytic Y ∧
    deviation p (r.spacing j) r.a.analytic Y +
      ((r.a.M j:ℝ)^2 - covered p (r.spacing j) r.a.analytic Y ∅) ≤ lossAt r j p Y := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  unfold lossAt
  rw [← add_sub_assoc]
  gcongr
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private lemma same_bill (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) :
    (encode r γ j p X).W (failed p (r.spacing j) (r.a.tol j) X) = W r j p X := by
  unfold W Record.W
  rfl

set_option maxHeartbeats 850000 in
lemma price_fibre (hv : r.a.Valid) (num : Numeric r.a) (cold : r.a.Cold)
    (res : Reserve r.a) (hg : geom r.a ≤ r.a.geometryBound) (hq : r.a.analytic ≤ 1/100)
    (hb : 101 ≤ r.a.B) (buf : ∀ i, 6*r.a.buffer+40 ≤ r.a.R i)
    (sp : r.Spaced j) (fe : FreeEnergy r j) (enc : Encoding r j B)
    (eq : B.encode = encode r) (hx : r.admissible j p X)
    (h : Hierarchy p (step r j) (active r j p X) N) :
    let b := B.encode (precision r.a) j p X
    ∀ Q, OnPiece B r (precision r.a) j p b Q →
    let y := ∫ x, x ∂Q
    let Y := b.placed p y
    ∀ m : ℕ, pieceCharge r j p b y m + b.word.length + r.a.C*(b.fixed+W r j p X) -
      r.a.C*m + (r.a.β*r.a.geometryBound⁻¹/4)*lossAt r j p Y -
      4*r.a.c₂*r.a.β*nClean r j p X N ≤ -r.a.c₀*r.a.β-r.a.c₂*r.a.β*(j+1) := by
  intro b Q hQ y Y m
  let γ := precision r.a
  let d := failed p (r.spacing j) (r.a.tol j) X
  obtain ⟨_,pos,_,_,_,_,_,_,_,mean⟩ := (enc γ res.low res.high p).2 X hx
  obtain ⟨sep,_,_,_,len,kf,wp,cost,depth⟩ := mean Q hQ
  have area : covered p (r.spacing j) r.a.analytic Y ∅ ≤ (r.a.M j:ℝ)^2 :=
    Faces.covered_le (spacing_pos hx) hq hv.2.2.1.le sep placed_domain hx.1
  have eb : b = encode r γ j p X := by unfold b; rw [eq]
  have ew : b.W d = W r j p X := by rw [eb]; exact same_bill _ _ _ _ _
  have kw : ((encode r γ j p X).fixed:ℝ) ≤ r.a.geometryBound*W r j p X := by
    rw [← eb,← ew]; exact kf
  obtain ⟨tree,gain⟩ := hierarchy_cost hx hb buf h (zero_le_one.trans res.geom) kw
  rw [← eb] at tree
  have w : 0 ≤ W r j p X := by
    rw [← ew]
    exact le_trans (by positivity) (b.W_lower d)
  have hp : 1 ≤ b.Wplus d := by
    rw [eb]
    exact (charges (γ := γ) hv sp hg hx).2.2.1
  have s := stress_bounds hv num fe sp
  obtain ⟨e,l⟩ := bill_loss r j p Y
  have k : (b.fixed:ℝ) ≤ r.a.geometryBound*W r j p X := by rw [eb]; exact kw
  have a : W r j p X ≤ r.a.geometryBound*b.Wplus d := by rw [← ew]; exact wp
  have c : b.Wplus d ≤ r.a.geometryBound*lossAt r j p Y := by
    refine le_trans cost (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans res.geom))
    unfold lossAt
    exact le_sub_iff_add_le.mpr (add_le_add_right area _)
  have u : (b.word.length:ℝ) ≤ r.a.geometryBound*((1+Real.log (1/precision r.a))*
      (1+b.occupied p (r.a.M j))+W r j p X+deviation p (r.spacing j) r.a.analytic Y) := by
    rw [← ew]; exact len
  have nc : 0 ≤ nClean r j p X N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have pos' : (1:ℝ) ≤ b.fixed := by exact_mod_cast pos
  exact price (skipped := m) (depth := b.depth p (r.spacing j) y)
    (cells := b.occupied p (r.a.M j)) (I := iso p (step r j) N j)
    (s := stress r j) (F := r.F j (r.spacing j))
    cold res j pos' (Nat.cast_nonneg _) w (Nat.cast_nonneg _) k a hp c
    (clean_count h) nc gain tree e area l s.1 s.2 depth u

end Orient.Rec
