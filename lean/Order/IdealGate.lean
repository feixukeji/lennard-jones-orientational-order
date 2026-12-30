import Order.IdealCorrection
import Orient.Rec.Fibre.Interior

noncomputable section
open LJ LJ.Local Set
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

lemma RegularNet.good {Y : Patch} {l θ τ q : ℝ} (g : RegularNet Y l θ τ)
    (lo : τ/4 ≤ q) (x : Plane) (m : x ∈ range Y) : Good l q (range Y) x := by
  obtain ⟨v,rfl⟩ := m
  have hl := g.length
  refine ⟨⟨v,rfl⟩,fun i => Y (v+eu i),fun _ _ h => eu_inj (add_left_cancel (g.injective h)),
    fun i => ⟨⟨_,rfl⟩,?_,?_⟩,?_,fun i => ?_⟩
  · exact fun e => eu_ne i (add_left_cancel ((g.injective e).trans (add_zero _).symm))
  · have u := (g.bounds (v+eu i) v).2
    rw [add_sub_cancel_left,Rigid.unit_norm,mul_one] at u
    linarith only [hl,u,mul_le_mul_of_nonneg_right g.upper hl.le]
  · rintro _ ⟨w,rfl⟩ h
    obtain ⟨i,eq⟩ := g.short (fun e => h.1 (congrArg Y e)) (by linarith only [hl,h.2])
    exact ⟨i,congrArg Y eq.symm⟩
  have cr := (le_div_iff₀ (sq_pos_of_pos hl)).mp (g.cross v i)
  exact ⟨(g.length_err (k := i) (by rw [add_sub_cancel_left])).trans lo,
    (g.length_err (k := i+2) (by rw [add_sub_add_left_eq_sub,eu_step])).trans lo,
    lt_of_lt_of_le (by positivity) cr⟩

variable {r : Run} {p : Period} {j : ℕ} [NeZero (r.a.M j)]

theorem ideal_gate (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a)
    (fine : Fine r.a) (s : r.Spaced j) (ref : r.reference j p)
    (it : Rec.Fibre.Interior r.a) (gg : r.gate = Concrete.gate r.a r.spacing)
    {u : Field (r.a.M j)} (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane)
    (i : Index r j) {k : ℕ} (hk : k ≤ r.a.topBit j) :
    let y := placeField r j p u x
    r.gate p (physical p y) (p.wrap (y i)) k = 1 := by
  intro y
  let X := physical p y
  have l : 16*r.a.η ≤ r.spacing j := sm.2.2 _ (s.1 _ le_rfl).1
  have ht := v.2.2.2.2.2.2.1
  have reg : RegularNet (net r j p u x) (r.spacing j) p.angle r.a.τ :=
    ⟨by linarith [v.2.2.1],ht,fine.1,
      net_close c.1 v.2.2.2.2.2.2.2.1 (drift_small v sm fine s le_rfl) h x⟩
  have fr := Rec.Fibre.frozen_spacing s ht it.2.2.1 it.2.2.2.1 reg.length hk
  have supp : Concrete.support p X = range (net r j p u x) := support_net ref u x
  rw [gg]
  refine it.2.2.2.2 j (p.lift (points X)) (p.wrap (y i)) (2^k) (one_le_pow₀ (by decide))
    _ _ fr ?_ ?_
  · change p.wrap (y i) ∈ Concrete.support p X
    rw [supp]
    obtain ⟨w,_,e⟩ := wrap_index ref u x i
    exact ⟨w,e.symm⟩
  intro z hz _
  change Good _ _ (Concrete.support p X) _
  change z ∈ Concrete.support p X at hz
  rw [supp] at hz ⊢
  exact reg.good (tolerance r.a ht j).1 _ hz

end Orient.Evo.Low
