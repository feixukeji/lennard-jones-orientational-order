import Order.ShortVariation
import Order.ShortSmooth
import Order.StaticStress

/-! The short-range part of Lemma A.1 for the actual conditional means.
The six spoke choices are averaged in both quadratic forms. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Pinned
open Concrete

theorem short_graph (w : Window) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ a in table w,
      ∀ l ∈ FinVol.interval a.w, ∀ {b : Record} {p : Period} {y : b.Space},
      Buffered a p b y l → ∀ G : Net b p y l a.analytic, ∀ phys,
        ContDiff ℝ 2 (G.short phys a R) ∧ ∀ u v : b.Space,
          c*G.gradient phys v ≤ Mod.D₂ (G.short phys a R) u v v ∧
          Mod.D₂ (G.short phys a R) u v v ≤ C*G.gradient phys v := by
  obtain ⟨c,C,hc,hC,bounds⟩ := pair_bounds w
  refine ⟨c,C,hc,hC,fun R hR => ?_⟩
  obtain ⟨δ,hd,pair⟩ := bounds R hR
  have small := lt_min hd (base_pos w)
  filter_upwards [pair,precision_range w (radius R) small,half_margin w] with a hp prec mar
  intro l mem b p y buffer G phys
  have geom := prec l mem G buffer
  have base : baseLength w ≤ l/2 := by rw [mar.1] at mem; exact base_le mem
  have pos : 0 < l := by linarith only [base_pos w,base]
  have sm := G.short_smooth pos (mar.2.2 l mem) ((min_le_right δ _).trans base)
    (fun s hs => (geom s hs).2) phys
  refine ⟨sm,fun u v => ?_⟩
  have est := G.short_variation (c := c) (C := C) (a := a) pos small geom
    (fun con fit => hp mem con le_rfl (fun i x hx => (fit i x hx).trans (min_le_left ..)))
    phys u v
  rw [G.short_second phys sm,Net.gradient]
  constructor <;> linarith only [est.1,est.2]

theorem mean_net {r : Run} {j : ℕ} {B : Book} {γ : ℝ} {p : Period} {b : Record}
    {Q : Measure b.Space} (enc : Encoding r j B) (a : 0 < γ) (u : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (hl : 0 < r.spacing j) (he : 0 < r.a.η) (hr : 2 ≤ r.a.buffer) :
    let y := ∫ x, x ∂Q
    Buffered r.a p b y (r.spacing j) ∧ Nonempty (Net b p y (r.spacing j) r.a.analytic) := by
  intro y
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have info := (enc γ a u p).2 X hX
  rw [e] at info
  obtain ⟨_,_,_,_,_,card,_,_,_,mean⟩ := info
  obtain ⟨sep,size,_,buffer,_⟩ := mean Q onP
  have bound : (2:ℝ) ≤ r.a.buffer := by exact_mod_cast hr
  have room : 13/10*r.spacing j ≤ r.a.buffer*r.spacing j :=
    mul_le_mul_of_nonneg_right (by linarith only [bound]) hl.le
  exact ⟨buffer,net_exists (size.trans card.symm) (fun i => (free_buffer hl room buffer i).1)
    he sep⟩

end Orient.Vib.Pinned
