import Order.RingMargin
import Orient.Rec.Fibre.Unmarked

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre

theorem ring_frame {r : Run} {j k : ℕ} {p : Period} {X : Cloud}
    {P : Patch} {v : Lattice}
    (R : Ready r j) (hx : r.admissible j p X) (hk : k ≤ r.a.topBit j)
    (mem : ∀ z ∈ ball (4*2^k+1), P (v+z) ∈ support p X)
    (cyc : ∀ z ∈ ball (4*2^k), Cyclic (r.spacing j) (r.a.tol j) (support p X)
      (P (v+z)) (fan P (v+z))) :
    Frame (support p X) (r.spacing (birth r.a k)) (2^k) (fun z => P (v+z)) := by
  have fr := frozen_spacing R.spaced R.valid.2.2.2.2.2.2.1 R.int.2.2.1 R.int.2.2.2.1
    (spacing_pos hx) hk
  have shift (z : Lattice) : fan (fun w => P (v+w)) z = fan P (v+z) := by
    funext d
    simp only [fan,add_assoc]
  refine ⟨mem,?_,?_⟩
  · intro z hz
    rw [shift]
    refine spokes_of_err fr.positive fr.tau.le (by linarith only [fr.small]) fun d => ?_
    obtain ⟨edge,side,turn⟩ := (cyc z hz).2 d
    exact ⟨fr.change edge,fr.change side,turn⟩
  intro z hz y hy ne dist
  rw [shift]
  exact (cyc z hz).1 y hy ⟨ne,by linarith only [dist,fr.bounds.2,fr.pos]⟩

theorem ring_site {r : Run} {j i : ℕ} {p : Period} {X : Cloud}
    {N : ℕ → Finset Plane} {c u : Plane} {γ : ℝ} {B : Book} {b : Record}
    (hx : r.admissible j p X) (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j) (hb : 1 < r.a.B) (hr : LargeR r.a)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (hu : u ∈ support p X)
    (low : 16*step r j i ≤ sepDist p c u) (high : sepDist p c u ≤ 50000*step r j i) :
    ∃ t ∈ ringSites r j p b i c, p.wrap u = p.wrap (b.lift t) := by
  obtain ⟨a,ha,pos⟩ := support_wrap hu
  have dist : sepDist p c a.1 = sepDist p c u := by
    rw [pos,← p.sep_wrap c (p.wrap u),p.wrap_eq (p.wrap_spec u).1,p.sep_wrap]
  have free := (clean_band hx hb hr net hij.le hc a ha
    (by linarith only [dist,low,net.pos i]) (by linarith only [dist,high,net.pos i])).1
  have info := (enc γ lo hi p).2 X hx
  rw [src] at info
  obtain ⟨_,_,_,pins,_,_,placed,_⟩ := info
  have mem : (a.1,(∅:Bits)) ∈ b.placed p b.lift := by
    rw [placed]
    exact mem_image_of_mem _ ha
  rcases mem_union.mp mem with pin | lift
  · obtain ⟨t,ht,e⟩ := mem_image.mp pin
    apply (free _).elim
    have key : b.K = fixed r j p X := by rw [← src,eq]; rfl
    rw [← key,pins]
    exact mem_image.mpr ⟨t,ht,congrArg Prod.fst e⟩
  obtain ⟨t,_,e⟩ := mem_image.mp lift
  have same : p.wrap u = p.wrap (b.lift t) := pos.symm.trans (congrArg Prod.fst e).symm
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,same⟩
  rw [← p.sep_wrap c (b.lift t),← same,p.sep_wrap]
  exact ⟨by linarith only [low,net.pos i],by linarith only [high,net.pos i]⟩

end Orient.Rec
