import Orient.Rec.Fibre.Drift
import Orient.Rec.Fibre.Factor

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Rigid

private lemma spoke_close (w : Plane) (lo : 1.3 ≤ ‖w‖) (hi : ‖w‖ ≤ 1.36) :
    ∃ i, dist w (T (eu i)) ≤ 0.94 := by
  let t := 0.62/‖w‖
  have hp : 0 < ‖w‖ := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*‖w‖ = 0.62 := div_mul_cancel₀ _ hp.ne'
  let x := t • w
  have ex : ‖x‖ = 0.62 := by rw [norm_smul,Real.norm_of_nonneg ht.le,ht']
  obtain ⟨i,h⟩ := annulus x ex.ge (by linarith)
  let v := T (eu i)
  have ne : ‖v‖ = 1 := unit_norm i
  have a : dist (x+x) v ≤ 0.8 := by
    have hh := pow_le_pow_left₀ dist_nonneg h 2
    change dist x v ^ 2 ≤ _ at hh
    rw [dist_eq_norm,norm_sub_sq_real,ne,ex] at hh
    apply le_of_sq_le_sq _ (by norm_num)
    rw [dist_eq_norm,norm_sub_sq_real,inner_add_left,← two_smul ℝ,norm_smul,ne,ex]
    norm_num
    linarith
  have b : dist w (x+x) ≤ 0.12 := by
    have t' : 0 ≤ 1-2*t := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (1-2*t)*‖w‖) hp
    rw [dist_eq_norm,← two_smul ℝ,show w - (2:ℝ) • x = (1-2*t) • w by
      rw [sub_smul,one_smul,mul_smul],norm_smul,Real.norm_of_nonneg t']
    linarith
  exact ⟨i,(dist_triangle _ (x+x) _).trans (by change _ + dist _ v ≤ _; linarith)⟩

variable {S : Set Plane} {ℓ l q τ : ℝ} {x z : Plane}

lemma clearance (hl : 0 < ℓ) (hp : 0 < q) (hs : q ≤ 1/1000)
    (h : Good ℓ q S x) (g : ∀ y ∈ S, near ℓ x y → Good ℓ q S y)
    (hz : z ∈ S) (ne : z ≠ x) (hi : ‖z-x‖ ≤ 1.36*ℓ) : near ℓ x z := by
  refine ⟨ne,?_⟩
  by_contra! lo
  let Z := ℓ⁻¹ • z
  let X := ℓ⁻¹ • x
  have hi' : ‖Z-X‖ ≤ 1.36 := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,inv_mul_le_iff₀ hl]
    linarith
  have lo' : 1.3 < ‖Z-X‖ := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,lt_inv_mul_iff₀ hl]
    linarith
  obtain ⟨a,f⟩ := some_fit hp.le (by linarith) (Code.rescale_good hl h)
  obtain ⟨i,t⟩ := spoke_close (rotP a (Z-X)) (by rw [LinearIsometryEquiv.norm_map]; exact lo'.le)
    (by rw [LinearIsometryEquiv.norm_map]; exact hi')
  obtain ⟨y,⟨u,hu,rfl⟩,hn,he⟩ := f.from_unit i
  let U := ℓ⁻¹ • u
  have neq : Z ≠ U := by
    intro e
    rw [e] at lo'
    change 1.3 < ‖ℓ⁻¹ • u-ℓ⁻¹ • x‖ at lo'
    linarith [hn.2]
  have b : 0.99 ≤ dist Z U := site_sep (by linarith)
    (Code.rescale_good hl (g _ hu ((Code.rescale_near hl).mp hn))) (mem_image_of_mem _ hz) neq
  have v := dist_triangle_right (rotP a (Z-X)) (rotP a (U-X)) (T (eu i))
  rw [(rotP a).isometry.dist_eq,dist_sub_right] at v
  change dist (rotP a (U-X)) _ ≤ _ at he
  linarith

def Cyclic (ℓ q : ℝ) (S : Set Plane) (x : Plane) (f : Fin 6 → Plane) :=
  (∀ y ∈ S, near ℓ x y → ∃ i, f i = y) ∧
  ∀ i, err ℓ (f i-x) ≤ q ∧ err ℓ (f (i+1)-f i) ≤ q ∧
    0 < Local.cross (f i-x) (f (i+1)-x)

lemma star_one {f : Fin 6 → Plane} (d : Frozen ℓ l q τ)
    (h : Good ℓ q S x) (g : ∀ y ∈ S, near ℓ x y → Good ℓ q S y)
    (cy : Cyclic ℓ q S x f) : Concrete.star S l τ (2*τ) 1.3 x f = 1 := by
  have hq : q ≤ 1/1000 := by linarith [d.small,d.hi]
  unfold Concrete.star
  refine Eq.trans (congrArg₂ (· * ·) (x' := (1:ℝ)) (y' := (1:ℝ)) ?_ ?_) (one_mul 1)
  · apply Finset.prod_eq_one
    intro i _
    obtain ⟨a,b,c⟩ := cy.2 i
    have e := d.area a (cy.2 (i+1)).1
      (by rw [sub_sub_sub_cancel_right]; exact b) c
    rw [fall_one (by linarith [d.tau]) (d.change a),fall_one (by linarith [d.tau]) (d.change b),
      rise_one (by norm_num) e,one_mul,one_mul]
  refine Eq.trans (tprod_congr (g := fun _ : S => (1:ℝ)) ?_) (by simp)
  intro y
  split
  · rfl
  next hn =>
    apply rise_one (by norm_num)
    rw [le_div_iff₀ d.positive]
    by_contra! he
    have t := clearance d.pos d.lo hq h g y.property (not_or.mp hn).1
      (by linarith [d.bounds.2,d.pos])
    exact (not_or.mp hn).2 (cy.1 _ y.property t)

end Orient.Rec.Fibre
