import SunHu.Droplet

/-! Free squares with arbitrary particle number, including the boundary.
The reference background is a sharp pair at one fixed spacing. -/
open LJ LJ.Low LJ.LowStatement MeasureTheory Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Thermal

def density (l : ℝ) := (√3/2*l^2)⁻¹
theorem density_pos {l : ℝ} (h : 0 < l) : 0 < density l := by unfold density; positivity

def apron (l L : ℝ) (S : Finset Site) :=
  ∀ p, p ∈ S ↔ ∃ z ∈ squareBox L, ‖triPoint l p-z‖ ≤ 1

variable {p : Powers} {l ε : ℝ}

theorem cover (p : Powers) (hl : 0 < l) {C D : ℝ} (c : 0 ≤ C) (d : 0 ≤ D)
    (e : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ S, apron l L S ∧
      C * bdS p.n l S + D * |(S.card:ℝ)-density l*L^2| ≤ ε*L^2 := by
  let u := ε/(2*(C+1)*(density l+1))
  have ρ := density_pos hl
  have v : 0 < u := by unfold u; positivity
  obtain ⟨a,r,ha,hr,b⟩ := bdS_le p.n_gt hl v
  obtain ⟨K,hK,h⟩ := sites_near hl
  obtain ⟨M,hM,t⟩ := bdr_near hl hr
  have small : C*u*density l ≤ ε/2 := by
    unfold u
    field_simp
    nlinarith
  let H := C*a*M + (D+C*u)*(K*density l)
  have hn : 0 ≤ H := by unfold H; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (36*H/ε)] with L x y
  have g : 0 < L := zero_lt_one.trans_le x
  obtain ⟨S,w⟩ := exists_sites_near hl (isCompact_squareBox L).isBounded
  obtain ⟨J,j,m⟩ := square_rim g
  have h₁ := h _ _ m (isCompact_squareBox _) S w
  rw [volume_squareBox g.le,ENNReal.toReal_ofReal (sq_nonneg _)] at h₁
  have u₁ : |(S.card:ℝ)-density l*L^2| ≤ K*density l*J.card := by
    have z := mul_le_mul_of_nonneg_left h₁ ρ.le
    rw [←abs_of_pos ρ,←abs_mul,abs_of_pos ρ] at z
    have r₁ : density l * (√3/2*l^2) = 1 := inv_mul_cancel₀ (by positivity)
    rw [mul_sub,mul_left_comm (density l) (S.card:ℝ),r₁,mul_one] at z
    linarith
  have u₂ : H * J.card ≤ ε/2*L^2 := by
    have q := mul_le_mul_of_nonneg_left (show (J.card:ℝ) ≤ 18*L by linarith) hn
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ e).mp y) g.le]
  refine ⟨S,w,?_⟩
  have u₃ : C * bdS p.n l S ≤ C*(u*S.card+a*(M*J.card)) :=
    mul_le_mul_of_nonneg_left ((b S).trans (by gcongr;exact t _ _ m _ w)) c
  have u₄ := mul_le_mul_of_nonneg_left (le_abs_self ((S.card:ℝ)-density l*L^2))
    (mul_nonneg c v.le)
  unfold H at u₂
  linarith [mul_le_mul_of_nonneg_left u₁ (show 0 ≤ D+C*u by positivity),
    mul_le_mul_of_nonneg_right small (sq_nonneg L)]

variable (P : SPair p.m p.n l)

theorem frozen (hl : 0 < l) {S : Finset Site} {L : ℝ} (w : apron l L S)
    {ι : Type} [Fintype ι] {x : ι → Plane}
    (hx : Function.Injective x) (m : ∀ i, x i ∈ squareBox L) :
    HB p.m p.n l S (sites l S) + (Gen.latEnergy p.m p.n l+P.cst/2)*
      ((Fintype.card ι:ℝ)-S.card) ≤ HF p.m p.n x := by
  have far (i) (j : {z : Site // z ∉ S}) : 1 < ‖x i - triPoint l j.1‖ :=
    lt_of_not_ge (fun t => j.2 ((w _).mpr ⟨_,m i,by rwa [norm_sub_rev]⟩))
  have r : Function.Injective (Sum.elim x fun j : {z : Site // z ∉ S} => triPoint l j.1) :=
    hx.sumElim (fun _ _ e => Subtype.ext (triPoint_injective hl e)) fun i j e => by
      have f := far i j
      rw [e,sub_self,norm_zero] at f
      norm_num at f
  have a := P.pairs_le hl r ∅ (by simp)
  rw [sum_empty] at a
  have d := P.dB_identity p.n_gt p.hm hl S x
  have v := P.K.quad_nonneg P.kpos (SPair.sgn S ι) (SPair.spt l S x)
  have b : HB p.m p.n l S x ≤ HF p.m p.n x := by
    exact add_le_of_nonpos_right (sum_nonpos fun i _ => tsum_nonpos fun j =>
      V_nonpos p.n_gt p.hm (far i j).le)
  have g : siteSum p.m p.n l / 2 = Gen.latEnergy p.m p.n l := by
    unfold siteSum Gen.latEnergy; ring
  rw [SPair.dB,add_div,g] at d
  linarith

theorem support (hl : 0 < l) (e : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {ι : Type} [Fintype ι] {x : ι → Plane},
      Function.Injective x → (∀ i, x i ∈ squareBox L) →
      (Gen.latEnergy p.m p.n l + P.cst/2)*Fintype.card ι -
        (P.cst/2*density l+ε)*L^2 ≤ HF p.m p.n x := by
  obtain ⟨C,hc,f⟩ := HB_sites_ge p.n_gt p.hm hl
  have d := div_nonneg P.cst_nonneg zero_le_two
  filter_upwards [cover p hl hc d e] with L a ι fi x hx m
  obtain ⟨S,w,b⟩ := a
  linarith [f S,frozen P hl w hx m,mul_le_mul_of_nonneg_left
    (le_abs_self ((S.card:ℝ)-density l*L^2)) d]

end SunHu.Thermal
