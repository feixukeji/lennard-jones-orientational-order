import Order.RingRange
import Order.RingFrame
import Order.RingStar
import Order.RegularEdge

noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

def ringPatch (r : Run) (j : ℕ) (p : Period) (X : Cloud) (i : ℕ) (c : Plane) (P : Patch) :=
  ∀ v, ringZone (r.a.R i) v →
    P v ∈ support p X ∧ 16*step r j i ≤ sepDist p c (P v) ∧
      sepDist p c (P v) ≤ 50000*step r j i ∧
      Fibre.Cyclic (r.spacing j) (r.a.tol j) (support p X) (P v) (Fibre.fan P v)

lemma patch_zone {a : Params} {i : ℕ} (hr : LargeR a) {v : Lattice}
    (m : v ∈ patch (a.R i) true) : ringZone (a.R i) v := by
  simpa using ring_range hr m (Nat.zero_le _) (Fibre.zero_mem _)

lemma zone_spoke {a : Params} {i : ℕ} (hr : LargeR a) {v : Lattice}
    (m : v ∈ patch (a.R i) true) (d : Fin 6) : ringZone (a.R i) (v+eu d) := by
  apply ring_range hr m (Nat.zero_le (a.topBit i))
  rw [Fibre.in_ball,Rigid.hex_one.mpr (show ∃ k, eu d = eu k from ⟨d,rfl⟩)]
  omega

variable {r : Run} {B : Book} {j i : ℕ} {p : Period} {b : Record}
    {X Y : Cloud} {P : Patch} {c : Plane} {γ : ℝ} {x : b.Space}
    {N : ℕ → Finset Plane} {Q : Measure b.Space}

lemma ring_pass (R : Fibre.Ready r j) (hr : LargeR r.a)
    (hx : r.admissible j p X) (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (scale : ∀ k ≤ r.a.topBit i, r.a.deepFactor*2^k ≤ (r.a.R i:ℝ)/1024)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (onP : OnPiece B r γ j p b Q)
    (h : ringPatch r j p X i c P) (pass : x ∉ wallHit r j p b i c) (d : Plane) :
    marginOK r.a i (fun v => moved p b x (P v)+d) := by
  have hb : 1 < r.a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dep := deep_ring hx net hc hij hb hr (by linarith [R.int.2.1]) scale enc eq lo hi
  rw [src] at dep
  have info := (enc γ lo hi p).2 X hx
  rw [src] at info
  have placed : b.placed p b.lift = X.image fun a => (a.1,∅) := info.2.2.2.2.2.2.1
  intro v hv k hk z hz
  obtain ⟨m,low,high,_⟩ := h v (patch_zone hr hv)
  obtain ⟨u,hu,center⟩ := ring_site hx net hc hij hb hr enc eq lo hi src m low high
  obtain ⟨ul,uh⟩ := (mem_filter.mp hu).2
  have hd := dep Q onP u ul uh k hk
  have fr := ring_frame (P := P) (v := v) R hx hd.1
    (fun t ht => (h _ (ring_range hr hv hk ht)).1)
    (fun t ht => (h _ (ring_range hr hv hk
      (Fibre.in_ball.mpr (Nat.le_succ_of_le (Fibre.in_ball.mp ht))))).2.2.2)
  rw [← Fibre.same_support placed] at fr
  apply ring_margin R.valid R.spaced R.int enc lo hi ⟨X,hx,src⟩ onP hd hu hk
    (by simpa using center) fr x pass
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
  refine List.mem_map.mpr ⟨f,hf,congrArg frob ?_⟩
  symm
  apply Fibre.test_shift (z := d) (one_le_pow₀ (by decide)) _ hf
  intro t _
  simp only [zero_add,Function.comp_apply]

lemma ring_stars (R : Fibre.Ready r j) (hr : LargeR r.a)
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (dst : B.encode γ j p Y = {b with lift := x})
    (h : ringPatch r j p X i c P) (v) (hv : v ∈ patch (r.a.R i) true) :
    Concrete.star (support p (keepBits (r.a.topBit i) Y)) (r.spacing i)
      (r.a.τ/2) r.a.τ 1.3 (moved p b x (P v)) (fun k => moved p b x (P (v+eu k))) = 1 := by
  obtain ⟨m,low,high,cy⟩ := h v (patch_zone hr hv)
  exact ring_star R hr hx hy net hc hij enc eq lo hi src dst m
    (fun k => (h _ (zone_spoke hr hv k)).1) low high cy

end Orient.Rec
