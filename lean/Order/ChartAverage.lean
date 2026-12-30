import Order.WallChart

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

theorem chart_average (phys : Bool) (u : b.Space) {s : G.Sites} {m r : ℕ}
    (h : G.chartAt s (8*m)) (hr : 0 < r) (hle : r ≤ 2*m)
    (j : Fin 6) (rev : Bool) (v : Lattice)
    (hv : -(m:ℤ) ≤ v.1 ∧ v.1 ≤ 0 ∧ -(m:ℤ) ≤ v.2 ∧ v.2 ≤ 0) :
    ‖Mod.four (Concrete.grad (G.diff phys u s ∘ turn j rev) r v)‖^2 ≤
      16*G.gradient phys u/(r:ℝ)^2 := by
  let X := G.diff phys u s ∘ turn j rev
  let P (a : ℕ × ℕ) : Lattice := v + ((a.1:ℤ),(a.2:ℤ))
  have base (a) (ha : a ∈ range r ×ˢ range r) : hex (P a) ≤ 4*m := by
    simp only [mem_product,mem_range] at ha
    simp only [P,hex,rad,Prod.fst_add,Prod.snd_add]
    omega
  have bound (w d : Lattice) (k : Fin 6) (hw : hex w ≤ 1) (hd : turn j rev d = eu k) :
      (∑ a ∈ range r ×ˢ range r, ‖Vib.edge X d (P a+w)‖^2) ≤ 2*G.gradient phys u := by
    let Z a := turn j rev (P a+w)
    have inj : Set.InjOn Z ↑(range r ×ˢ range r) := by
      intro a _ c _ eq
      have same : P a = P c := add_right_cancel (Rec.Fibre.Mesh.iso_index j rev eq)
      simpa [P,Prod.ext_iff] using same
    have inside (a) (ha : a ∈ range r ×ˢ range r) :
        hex (Z a) ≤ 8*m ∧ hex (Z a+eu k) ≤ 8*m := by
      have start : hex (Z a) ≤ 4*m+1 := by
        unfold Z
        rw [Rec.Fibre.turn_hex]
        exact (Rec.Fibre.hex_add _ _).trans (Nat.add_le_add (base a ha) hw)
      have step := Rec.Fibre.hex_add (Z a) (eu k)
      rw [Rigid.hex_one.mpr ⟨k,rfl⟩] at step
      omega
    refine le_trans (le_of_eq ?_) (G.chart_sum phys h Z k inj inside u)
    refine sum_congr rfl fun a _ => ?_
    simp only [Vib.edge,X,Function.comp_apply,Rec.Fibre.turn_add j rev _ d,hd,Z]
  have cells : (∑ a ∈ range r ×ˢ range r, ‖Mod.four (Concrete.cell X (P a))‖^2) ≤
      16*G.gradient phys u := by
    have ex (w) (hw : hex w ≤ 1) := bound w Mod.dx j hw (by simp [turn,Mod.dx])
    have ey (w) (hw : hex w ≤ 1) :=
      bound w Mod.dy (if rev then j-1 else j+1) hw (by simp [turn,Mod.dy])
    have x := ex 0 (by decide)
    have y := ey 0 (by decide)
    simp only [add_zero] at x y
    refine (sum_le_sum fun a _ => Mod.cell_sq X (P a)).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib]
    linarith only [x,y,ex Mod.dy (by decide),ey Mod.dx (by decide)]
  have pos : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [Concrete.grad,map_smul,← sum_product',map_sum,norm_smul,
    Real.norm_of_nonneg (by positivity),mul_pow]
  refine (mul_le_mul_of_nonneg_left (Mod.sum_square _ _) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cells
    (by positivity)) (by positivity)).trans_eq ?_
  rw [card_product,card_range,Nat.cast_mul]
  field_simp

end Orient.Vib.Pinned.Net
