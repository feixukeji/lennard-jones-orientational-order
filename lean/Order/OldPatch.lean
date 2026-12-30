import Order.RingPatch
import Order.ChannelOne
import Order.DetectOne
import Orient.Swap.Str.Levels

noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

lemma motion_affine (R : ℕ) (l : ℝ) (p : Period) (ν : Channel) :
    Vib.AffinePatch (motion R l p ν) := by
  intro i j
  simp only [motion,triPoint_add,triPoint_zero,map_zero,map_add]
  abel

lemma active_realization {r : Run} {j i : ℕ} {p : Period} {X Y : Cloud}
    {c : Plane} {N : ℕ → Finset Plane} {γ : ℝ} {B : Book} {b : Record} {x : b.Space}
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (net : Hierarchy p (step r j) (active r j p X) N) (hc : c ∈ clean r j p X N i)
    (eq : B.encode = encode r) (src : B.encode γ j p X = b)
    (dst : B.encode γ j p Y = {b with lift := x}) : c ∈ active r j p Y i := by
  rw [eq] at src dst
  have same := (equal_active (γ := γ) hx hy
    ((congrArg Record.word src).trans (congrArg Record.word dst.symm))
    ((congrArg Record.K src).trans (congrArg Record.K dst.symm))).2.2
  rw [← same]
  exact (net.net i).sub (mem_filter.mp (mem_filter.mp hc).1).1

theorem old_patch {a : Params} {U : Correction} {j i : ℕ} {p : Period} {X Y A : Cloud}
    {N : ℕ → Finset Plane} {c z : Plane} {P W F : Patch} {b : Record} {x : b.Space}
    {Q : Measure b.Space} {γ : ℝ}
    (R : Fibre.Ready (run a U) j) (hr : LargeR a)
    (hx : (run a U).admissible j p X) (hy : (run a U).admissible j p Y)
    (net : Hierarchy p (step (run a U) j) (active (run a U) j p X) N)
    (hc : c ∈ clean (run a U) j p X N i) (hij : i < j)
    (scale : ∀ k ≤ a.topBit i, a.deepFactor*2^k ≤ (a.R i:ℝ)/1024)
    (enc : Encoding (run a U) j (book a U)) (lo : 0 < γ) (hi : γ < 1)
    (src : (book a U).encode γ j p X = b) (dst : (book a U).encode γ j p Y = {b with lift := x})
    (onP : OnPiece (book a U) (run a U) γ j p b Q)
    (cz : 0 < a.cz) (le : a.cz ≤ (run a U).spacing j)
    (hC : 0 < a.C₁) (he : 0 < a.c₁*a.τ)
    (size : 10*a.b+2*(a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))/2^(a.topBit i) ≤ a.c₁*a.τ)
    (h : ringPatch (run a U) j p X i c P) (pass : x ∉ wallHit (run a U) j p b i c)
    (close : sepDist p c z < discRadius a i)
    (sub : A ⊆ keepBits (a.topBit i) Y)
    (agree : ∀ v ∈ extend (patch (a.R i) true), W v = moved p b x (P v)) :
    let r := run a U
    let n := a.R i
    let ν : Channel := (z,keepBits (a.topBit i) Y \ A,F)
    let T := motion n (r.spacing i) p ν
    W ∈ completions a i p ν A true →
    (∀ v ∈ (patch n true).filter (· ∈ Concrete.band a i), ‖W v-z‖ ≤ K₀ a*n) →
    ‖centre n p ν - liftAt p z c‖ ≤ discRadius a i →
    (let O := rotP (angle n p ν)
     frob (matrix n p ν - (O !₂[r.spacing i,0],O !₂[0,r.spacing i])) ≤ r.spacing i/100) →
    (∀ v ∈ extend (patch n true), ‖(W-T) v‖ ≤ a.C₁*a.lam*(n:ℝ)^(1/8:ℝ)) →
    (∀ k ∈ Icc 1 (12*Nat.clog 2 n), 0 < mesh a n k ∧
      ∀ D ∈ rectangles a n k, ‖mean D (W-T)‖ ≤ a.C₁*a.lam*((n:ℝ)/mesh a n k)^(1/8:ℝ)) →
    1 ≤ r.prelim i p z Y := by
  intro r n ν T mem inside fit polar pos avg
  have hb : 1 < a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := R_pos hx hb i
  have act := active_realization hx hy net hc rfl src dst
  have det := detect_one (ν := ν) R.spaced hy R.valid.2.2.2.2.2.2.1 R.int.2.2.1
    R.int.2.2.2.1 hb hij act cz le close fit polar
  have margin : marginOK (run a U).a i (moved p b x ∘ P) := by
    simpa only [add_zero,Function.comp_def] using ring_pass R hr hx net hc hij scale enc rfl lo hi
      src onP h pass 0
  have reg := regular_patch hR hC he R.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    R.valid.2.2.2.2.2.2.2.1 hr size (motion_affine n (r.spacing i) p ν) margin
    (fun v hv => agree v (Swap.in_extended hv)) pos avg
  refine channel_one (l := r.spacing) sub mem ?_ ?_ reg det
  · intro v hv
    have g : 0 < K₀ a := mul_pos (by norm_num)
      (add_pos one_pos (Gen.spacing_pos (hn _) a.w.hm))
    have e : 0 < K₀ a*n := mul_pos g (Nat.cast_pos.mpr hR)
    exact Fibre.fall_one (by linarith only [e]) (inside _ hv)
  intro v hv
  have spoke (k) : W (v+eu k) = moved p b x (P (v+eu k)) :=
    agree _ (mem_union_right _ (mem_image.mpr ⟨(v,k),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩))
  simp only [agree v (Swap.in_extended hv),spoke]
  exact ring_stars R hr hx hy net hc hij enc rfl lo hi src dst h v hv

end Orient.Rec
