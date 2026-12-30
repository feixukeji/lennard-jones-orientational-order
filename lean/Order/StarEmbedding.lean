import Order.FaceEmbed
import Orient.Rec.Fibre.Factor

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

theorem star_embedding {S : Config} {V : Finset Lattice} {P : Patch} {l τ : ℝ}
    (hl : 0 < l) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (live : ∀ v ∈ extend V, P v ∈ S.val) (inj : Set.InjOn P ↑(extend V))
    (test : ∀ v ∈ V, Concrete.star S.val l (τ/2) τ 1.3 (P v) (fun i => P (v+eu i)) = 1) :
    embedded V P S.val := by
  have close {x y : Plane} (h : err l (y-x) ≤ τ) : near l x y := by
    obtain ⟨lo, hi⟩ := abs_le.mp (Fibre.err_len hl h)
    have small := mul_le_mul_of_nonneg_right hs hl.le
    constructor
    · intro e
      rw [e, sub_self, norm_zero] at lo
      linarith only [lo, small, hl]
    linarith only [hi, small, hl]
  have checked (v) (hv : v ∈ V) : Good l τ S.val (P v) ∧
      ∀ i : Fin 6, near l (P v) (P (v+eu i)) ∧ near l (P (v+eu i)) (P (v+eu (i+1))) := by
    let f (i : Fin 6) := P (v+eu i)
    have mem (i : Fin 6) : v+eu i ∈ extend V :=
      mem_union_right _ (mem_image.mpr ⟨(v,i), mem_product.mpr ⟨hv, mem_univ _⟩, rfl⟩)
    have injective : Function.Injective f :=
      fun i j e => Fibre.eu_inj (add_left_cancel (inj (mem i) (mem j) e))
    have nz : Concrete.star S.val l (τ/2) τ 1.3 (P v) f ≠ 0 :=
      ne_of_eq_of_ne (test v hv) one_ne_zero
    unfold Concrete.star at nz
    obtain ⟨tests, extra⟩ := mul_ne_zero_iff.mp nz
    have edge (i : Fin 6) : err l (f i-P v) ≤ τ ∧ err l (f (i+1)-f i) ≤ τ ∧
        0 < Local.cross (f i-P v) (f (i+1)-P v) := by
      have gap : τ/2 < τ := by linarith only [ht]
      obtain ⟨lengths, turn⟩ := mul_ne_zero_iff.mp (prod_ne_zero_iff.mp tests i (mem_univ i))
      obtain ⟨a, b⟩ := mul_ne_zero_iff.mp lengths
      exact ⟨(Fibre.fall_ne gap a).le, (Fibre.fall_ne gap b).le,
        (div_pos_iff_of_pos_right (pow_pos hl 2)).mp
          (lt_trans (by norm_num) (Fibre.rise_ne (by norm_num) turn))⟩
    refine ⟨⟨live v (mem_union_left _ hv), f, injective,
      fun i => ⟨live _ (mem i), close (edge i).1⟩, ?_, edge⟩,
      fun i => ⟨close (edge i).1, close (edge i).2.1⟩⟩
    intro z hz hn
    by_contra miss
    have off : rise 1.3 1.34 (‖z-P v‖/l) = 0 := by
      by_contra nonzero
      have far := (lt_div_iff₀ hl).mp (Fibre.rise_ne (by norm_num) nonzero)
      linarith only [far, hn.2]
    exact extra (Fibre.vanishes ⟨z, hz⟩ (by
      rw [ite_eq_right (show ¬(z = P v ∨ z ∈ Set.range f) from not_or.mpr ⟨hn.1, miss⟩)]
      exact off))
  exact Faces.face_embed hl (show τ ≤ 1/100 by linarith only [hs])
    (fun v hv => (checked v hv).1) (fun v hv => (checked v hv).2)

end Orient.Rec
