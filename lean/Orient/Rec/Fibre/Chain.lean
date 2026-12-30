import Orient.Rec.Fibre.Walls

/-! An edge estimate implies the full estimate (4.3), without extending
the displacement into the holes. Move the free endpoint of a pair by a
spoke that shortens the distance. A pair of pins has zero displacement. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

private lemma advance_unit {q : ℝ} {S : Set Plane} {x y : Plane}
    (h : Good 1 q S x) (hp : 0 < q) (hs : q ≤ 1/1000)
    (far : 1.3 < ‖y-x‖) :
    ∃ z ∈ S, near 1 x z ∧ ‖y-z‖ + 0.1 ≤ ‖y-x‖ := by
  obtain ⟨a,t⟩ := Rigid.some_fit hp.le (by linarith) h
  let w := rotP a (y-x)
  have ew : ‖w‖ = ‖y-x‖ := (rotP a).norm_map _
  have pw : 0 < ‖w‖ := by linarith
  let c := 0.62/‖w‖
  have pc : 0 < c := by unfold c; positivity
  have ec : c*‖w‖ = 0.62 := div_mul_cancel₀ _ pw.ne'
  let r := c • w
  have nr : ‖r‖ = 0.62 := by rw [norm_smul,Real.norm_of_nonneg pc.le,ec]
  obtain ⟨i,e⟩ := Rigid.annulus r nr.ge (by linarith)
  obtain ⟨z,m,n,d⟩ := t.from_unit i
  have a₁ : dist (r+r) (Rigid.T (eu i)) ≤ 0.8 := by
    have hh := pow_le_pow_left₀ dist_nonneg e 2
    rw [dist_eq_norm,norm_sub_sq_real,Rigid.unit_norm,nr] at hh
    apply le_of_sq_le_sq _ (by norm_num)
    rw [dist_eq_norm,norm_sub_sq_real,inner_add_left,← two_smul ℝ,norm_smul,Rigid.unit_norm,nr]
    norm_num
    linarith
  have b : dist w (r+r) = ‖w‖-1.24 := by
    have g : 0 ≤ 1-2*c := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (1-2*c)*‖w‖) pw
    rw [dist_eq_norm,← two_smul ℝ,show w-(2:ℝ) • r = (1-2*c) • w by
      rw [sub_smul,one_smul,mul_smul],norm_smul,Real.norm_of_nonneg g]
    linarith
  have v := dist_triangle_right w (rotP a (z-x)) (Rigid.T (eu i))
  have u := dist_triangle w (r+r) (Rigid.T (eu i))
  have eq : dist w (rotP a (z-x)) = ‖y-z‖ := by
    rw [show w = rotP a (y-x) from rfl,(rotP a).isometry.dist_eq,dist_sub_right,dist_eq_norm]
  exact ⟨z,m,n,by linarith⟩

variable {ℓ q ε : ℝ} {S : Set Plane}

lemma advance {x y : Plane} (hl : 0 < ℓ) (h : Good ℓ q S x) (hp : 0 < q)
    (hs : q ≤ 1/1000) (ne : x ≠ y) (hy : y ∈ S) :
    ∃ z ∈ S, near ℓ x z ∧ ‖y-z‖ + 0.1*ℓ ≤ ‖y-x‖ := by
  by_cases hn : near ℓ x y
  · exact ⟨y,hy,hn,by rw [sub_self,norm_zero]; linarith [good_gap hl (by linarith) h hy ne.symm]⟩
  let w := fun x : Plane => ℓ⁻¹ • x
  have t (x y) : ‖w x-w y‖ = ℓ⁻¹*‖x-y‖ := by
    unfold w; rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
  have u : 1.3 < ‖w y-w x‖ := by
    rw [t,lt_inv_mul_iff₀ hl]
    exact lt_of_not_ge fun l => hn ⟨ne.symm,by linarith⟩
  obtain ⟨_,⟨z,m,rfl⟩,n,d⟩ := advance_unit (rescale_good hl h) hp hs u
  refine ⟨z,m,(rescale_near hl).mp n,?_⟩
  change ‖w y-w z‖ + _ ≤ ‖w y-w x‖ at d
  rw [t,t] at d
  have e := (le_inv_mul_iff₀ hl).mp d
  rw [mul_add,mul_inv_cancel_left₀ hl.ne'] at e
  linarith

theorem chain (hl : 0 < ℓ) (he : 0 < ε) (hp : 0 < q) (hs : q ≤ 1/1000)
    {u : Plane → Plane} (anchors : ∀ x ∈ S, u x = 0 ∨ Good ℓ q S x)
    (edges : ∀ x ∈ S, ∀ y ∈ S, near ℓ x y → ‖u x-u y‖ ≤ 0.1*ε*ℓ) :
    ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ ε*‖x-y‖ := by
  suffices ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ n*(0.1*ℓ) → ‖u x-u y‖ ≤ ε*‖x-y‖ by
    intro x hx y hy
    obtain ⟨n,hn⟩ := exists_nat_gt (‖x-y‖/(0.1*ℓ))
    exact this n x hx y hy ((div_lt_iff₀ (by positivity)).mp hn).le
  intro n
  induction n with
  | zero =>
    intro x _ y _ l
    simp only [Nat.cast_zero,zero_mul] at l
    simp [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm l (norm_nonneg _)))]
  | succ n ih =>
    have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (l : ‖x-y‖ ≤ ((n+1:ℕ):ℝ)*(0.1*ℓ))
        (g : Good ℓ q S x) : ‖u x-u y‖ ≤ ε*‖x-y‖ := by
      by_cases e : x = y
      · simp [e]
      obtain ⟨z,m,h,t⟩ := advance hl g hp hs e hy
      rw [norm_sub_rev y z,norm_sub_rev y x] at t
      rw [Nat.cast_succ] at l
      exact (norm_sub_le_norm_sub_add_norm_sub _ (u z) _).trans (by
        linarith [edges _ hx _ m h,ih _ m _ hy (by linarith),mul_le_mul_of_nonneg_left t he.le])
    intro x hx y hy l
    rcases anchors _ hx with f|g
    · rcases anchors _ hy with k|t
      · rw [f,k,sub_self,norm_zero]; positivity
      rw [norm_sub_rev,norm_sub_rev x y]
      exact step y hy x hx (by rw [norm_sub_rev]; exact l) t
    exact step _ hx _ hy l g

def displacement (p : Period) (b : Record) (z : b.Space) (x : Plane) := moved p b z x - x

lemma displacement_eq {b : Record} {p : Period} {z : b.Space} (x : Plane) :
    displacement p b z x = displacement p b z (p.wrap x) := by
  simp only [displacement,moved,p.wrap_eq (p.wrap_spec _).1]
  split <;> simp

lemma relative_of_edges {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X : Cloud}
    {B : Book} {b : Record} (hx : r.admissible j p X) (d : Discrete r j B γ p X b)
    (v : r.a.Valid) (mar : StarMargin r.a) (z : b.Space)
    (e : ∀ x ∈ support p X, ∀ y ∈ support p X, near (r.spacing j) x y →
      ‖displacement p b z x-displacement p b z y‖ ≤ 0.1*r.a.ε*r.spacing j) :
    b.rel p r.a.ε b.lift z := by
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [d.placed,d.card]
    exact Finset.card_image_of_injOn fun _ ha _ hc e =>
      fst_inj v.2.2.1 hx.2.2.2.2 ha hc (Prod.mk.inj e).1
  have a (i : b.Label) (w) : displacement p b z (b.copies p b.lift (i,w)) =
      b.pos z i-b.pos b.lift i := by rw [displacement,moved_copy ct]; simp [Record.copies]
  have src : range (b.copies p b.lift) = support p X := by
    rw [Record.range_copies,same_support d.placed]
  have pins : ∀ x ∈ support p X, displacement p b z x = 0 ∨
      Good (r.spacing j) (r.a.tol j) (support p X) x := by
    intro x h
    rw [← src] at h
    obtain ⟨⟨i|i,w⟩,rfl⟩ := h
    · left; rw [a]; exact sub_self _
    right
    apply unwrapped_good (src ▸ mem_range_self _)
    rw [Record.wrap_copies]
    exact (free_good hx d.sel d.pins d.card v.2.2.1 d.placed).2.1 i
  intro i k w
  have m (i) : b.copies p b.lift i ∈ support p X := src ▸ mem_range_self _
  have u := chain (spacing_pos hx) v.2.2.2.2.2.2.2.2.1 (mar.2 j).1 (mar.2 j).2.1 pins e
    _ (m (i,w)) _ (m (k,0))
  rw [a,a] at u
  simpa only [Record.copies,p.shift_zero,add_zero,add_sub_right_comm] using u

end Orient.Rec.Fibre
