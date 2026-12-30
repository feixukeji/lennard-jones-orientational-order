import Order.TrimSector
import Order.StarEmbedding
import Order.RingLive
import Order.PositionCap

noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

def fitTest (r : Run) (i : ℕ) (p : Period) (c z : Plane) (W : Patch) :=
  let n := r.a.R i
  let ν := trial r.a i p W z
  let T := motion n (r.spacing i) p ν
  let O := rotP (angle n p ν)
  ‖centre n p ν - liftAt p z c‖ ≤ discRadius r.a i ∧
  frob (matrix n p ν - (O !₂[r.spacing i,0],O !₂[0,r.spacing i])) ≤ r.spacing i/100 ∧
  (∀ v ∈ extend (patch n true), ‖(W-T) v‖ ≤ r.a.C₁*r.a.lam*(n:ℝ)^(1/8:ℝ)) ∧
  (∀ k ∈ Icc 1 (12*Nat.clog 2 n), ∀ D ∈ rectangles r.a n k,
    ‖mean D (W-T)‖ ≤ r.a.C₁*r.a.lam*((n:ℝ)/mesh r.a n k)^(1/8:ℝ))

lemma fitted_labels {r : Run} {B : Book} {j i : ℕ} {p : Period} {X Y : Cloud}
    {N : ℕ → Finset Plane} {c z : Plane} {P : Patch} {b : Record} {x : b.Space}
    {Q : Measure b.Space} {γ : ℝ}
    (R : Fibre.Ready r j) (hr : LargeR r.a)
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (scale : ∀ k ≤ r.a.topBit i, r.a.deepFactor*2^k ≤ (r.a.R i:ℝ)/1024)
    (enc : Encoding r j B) (same : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (dst : B.encode γ j p Y = {b with lift := x})
    (onP : OnPiece B r γ j p b Q)
    (cz : 0 < r.a.cz) (le : r.a.cz ≤ r.spacing j)
    (size : 10*r.a.b+2*(r.a.C₁*r.a.lam*(r.a.R i:ℝ)^(1/8:ℝ))/2^(r.a.topBit i) ≤ r.a.c₁*r.a.τ)
    (edge : r.a.c₁*r.a.τ ≤ r.spacing i/1000)
    (dist : r.a.C₁*r.a.lam*(r.a.R i:ℝ)^(1/8:ℝ) ≤ r.spacing i*r.a.R i/10000)
    (h : ringPatch r j p X i c P)
    (inj : Set.InjOn P ↑(extend (patch (r.a.R i) true)))
    (pass : x ∉ wallHit r j p b i c)
    (close : sepDist p c z < discRadius r.a i)
    (fit : fitTest r i p c z (cutSource r.a i p b x P)) :
    let W := cutSource r.a i p b x P
    let Z := keepBits (r.a.topBit i) Y
    (∀ v ∈ (patch (r.a.R i) true).filter (· ∈ Concrete.band r.a i), ‖W v-z‖ ≤ K₀ r.a*r.a.R i) ∧
    ∃ A ⊆ Z, W ∈ completions r.a i p (z,Z \ A,outsideLabels r.a i p W) A true := by
  intro W Z
  let a := r.a
  let n := r.a.R i
  let V := patch n true
  let ν := trial r.a i p W z
  have hb : 1 < a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR : 0 < n := R_pos hx hb i
  have ht : 0 < a.τ := R.valid.2.2.2.2.2.2.1
  obtain ⟨hl,hi',hj,sl⟩ := old_spacing R hij (spacing_pos hx)
  change fitTest r i p c z W at fit
  obtain ⟨center,_,pos,_⟩ := fit
  have eq : ∀ v ∈ extend V, W v = moved p b x (P v) := fun _ hv => cut_agree _ hv
  have flags : marginOK r.a i (moved p b x ∘ P) := by
    simpa only [add_zero,Function.comp_def] using ring_pass R hr hx net hc hij scale enc same lo hi
      src onP h pass 0
  obtain ⟨wind,area⟩ := fitted_contour (a := a) (i := i) (p := p) (ν := ν) (W := W)
    (P := moved p b x ∘ P) hr R.valid.2.2.2.2.2.2.2.1
    hl edge dist size flags eq pos
  obtain ⟨live,iw,zero⟩ := ring_live (W := W) R hr hx hy net hc hij enc same lo hi src dst h eq inj
  have embed : embedded V W (support p Z) :=
    star_embedding (S := p.lift (points Z)) hl ht R.int.2.2.1 live iw
      (cut_stars R hr hx hy net hc hij enc same lo hi src dst h)
  have fixed := centre_fixed hx net ((in_rings (u := (i,c)) (N := N) (r := r)
    (j := j) (p := p) (X := X)).mpr ⟨hij,hc⟩)
  have lift := disc_lift (fixed_domain hx fixed) (disc_room hx hb hij.le cz le).2.1 close
  have near : ‖centre n p ν-z‖ ≤ 2*discRadius a i :=
    (norm_sub_le_norm_sub_add_norm_sub _ (liftAt p z c) _).trans
      ((add_le_add center lift.le).trans_eq (two_mul _).symm)
  have cap := position_cap (W := W) (t := centre n p ν) (θ := angle n p ν) hx hb hij hr hl hi' hj sl le near
    (fun v hv => (pos v hv).trans dist)
  obtain ⟨sep,dom⟩ := trim_sector hy (a.topBit i)
  obtain ⟨A,sub,mem⟩ := old_labels (Y := Z) (W := W) (a := r.a) (i := i) (p := p) (z := z) hR sep dom
    live zero (fun v hv => (cap v hv).1) wind (fun _ hv => ite_eq_right hv) iw embed area
  exact ⟨fun v hv => (cap v (Swap.in_extended (mem_filter.mp hv).1)).2,A,sub,mem⟩

end Orient.Rec
