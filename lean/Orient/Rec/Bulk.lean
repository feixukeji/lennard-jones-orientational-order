import Orient.Rec.Mean
import Orient.Rec.Select

/-! The bulk and area terms in §5.3. The cancellation uses the actual
chemical potential and the spacing equation at the current stage. -/
noncomputable section
open LJ LJ.Exp Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec

def stress (r : Run) (j : ℕ) := r.spacing j * deriv (r.F j) (r.spacing j)/2
def excess (r : Run) (j : ℕ) (p : Period) (Y : Cloud) :=
  p.energy r.a.w.m r.a.w.n (points Y) - Exp.muT r.a.w.m r.a.w.n (r.tRef j) * Y.card +
    gT r.a.w.m r.a.w.n (r.tRef j) * (r.a.M j:ℝ)^2
def lossAt (r : Run) (j : ℕ) (p : Period) (Y : Cloud) :=
  deviation p (r.spacing j) r.a.analytic Y + failed p (r.spacing j) r.a.analytic Y +
    (r.a.M j:ℝ)^2 - covered p (r.spacing j) r.a.analytic Y ∅

variable {r : Run} {j : ℕ} {p : Period} {B : Book} {γ : ℝ}

lemma bulk_identity (sp : r.Spaced j) (Y : Cloud) (b : Record)
    (h : b.fixed+b.free = Y.card) (A : ℝ) (p : Period) :
    r.a.β*r.a.μ*Y.card + (-r.a.β*p.energy r.a.w.m r.a.w.n (points Y) +
      b.free*(r.F j (r.spacing j)-Real.log r.a.β) + stress r j*(A-b.free)) - r.pressure j =
    -r.a.β*excess r j p Y + stress r j*(A-(r.a.M j:ℝ)^2) +
      b.fixed*(Real.log r.a.β-r.F j (r.spacing j)+stress r j) := by
  have eq := (sp.1 j le_rfl).2.2
  unfold excess Run.pressure stress
  rw [← h,Nat.cast_add]
  unfold Exp.muT at eq ⊢
  linear_combination ((b.fixed:ℝ)+b.free-(r.a.M j:ℝ)^2) * eq

lemma placed_domain {b : Record} {y : b.Space} :
    ∀ x ∈ b.placed p y, x.1 ∈ p.domain := by
  rw [Record.placed_eq]
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (p.wrap_spec _).1

lemma static_area (st : StaticBound r j) (hr : r.reference j p) (Y : Cloud)
    (hs : separated p r.a.η Y) (hd : ∀ x ∈ Y, x.1 ∈ p.domain)
    (hβ : 0 ≤ r.a.β) (b : Record) (hk : b.fixed = b.K.card) :
    let ℓ := r.spacing j
    let J := covered p ℓ r.a.analytic Y ∅
    let A := covered p ℓ r.a.analytic Y b.K;
    -r.a.β*excess r j p Y + stress r j*(A-(r.a.M j:ℝ)^2) ≤
      -r.a.β*r.a.geometryBound⁻¹*lossAt r j p Y +
      stress r j*(J-(r.a.M j:ℝ)^2) + |stress r j| * r.a.geometryBound*b.fixed := by
  intro ℓ J A
  have e := st p hr Y hs hd b.K
  have le : r.a.geometryBound⁻¹*lossAt r j p Y ≤ excess r j p Y := e.1
  have u : 0 ≤ J-A := e.2.1
  have v : J-A ≤ r.a.geometryBound*b.fixed := by rw [hk]; exact e.2.2
  linarith [mul_le_mul_of_nonneg_left le hβ,
    mul_le_mul_of_nonneg_right (neg_le_abs (stress r j)) u,
    mul_le_mul_of_nonneg_left v (abs_nonneg (stress r j))]

def pieceCharge (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) (m : ℕ) :=
  let ℓ := r.spacing j
  let J := covered p ℓ r.a.analytic (b.placed p y) ∅
  let E := deviation p ℓ r.a.analytic (b.placed p y);
  -r.a.β*r.a.geometryBound⁻¹*lossAt r j p (b.placed p y) +
    stress r j*(J-(r.a.M j:ℝ)^2) +
    b.fixed*(Real.log r.a.β-r.F j ℓ+stress r j + |stress r j| * r.a.geometryBound) +
    r.a.C*(E+b.depth p ℓ y+m) + r.a.logErr j

set_option maxHeartbeats 500000 in
theorem piece_bound (sp : r.Spaced j) (st : StaticBound r j) (enc : Encoding r j B)
    (cmp : Comparison r j B) (hβ : 0 ≤ r.a.β) (h₀ : 0 < γ) (h₁ : γ < 1)
    {X : Cloud} (hx : r.admissible j p X) :
    let b := B.encode γ j p X
    ∀ Q H, OnPiece B r γ j p b Q → Entropy (b := b) Q H →
    let y := ∫ x, x ∂Q
    let L := B.walls r j p b y
    ∀ skip : Finset (Fin L.length),
      let cost := ∫⁻ x, ∑ i ∈ skipᶜ, L.get i x ∂Q
      cost ≠ ⊤ →
      r.a.β*r.a.μ*X.card + H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - cost.toReal -
        r.pressure j ≤ pieceCharge r j p b y skip.card := by
  intro b Q H hQ hH y L skip cost hc
  obtain ⟨_,_,hk,_,_,count,_,_,_,mean⟩ := (enc γ h₀ h₁ p).2 X hx
  obtain ⟨hs,hy,_⟩ := mean Q hQ
  have ref : b.lift ∈ B.piece r γ j p b := ⟨X,hx,rfl⟩
  have vib := cmp γ h₀ h₁ p b Q H ref hQ hH skip hc
  let Y := b.placed p y
  let A := covered p (r.spacing j) r.a.analytic Y b.K
  have stat := static_area st hx.1 Y hs placed_domain hβ b hk
  have eq := bulk_identity sp Y b (count.trans hy.symm) A p
  have c : Y.card = X.card := hy
  rw [c] at eq
  unfold pieceCharge
  dsimp only at stat vib ⊢
  unfold stress at eq stat ⊢
  unfold A at eq
  unfold Y at eq stat
  linarith only [vib,eq,stat]

end Orient.Rec
