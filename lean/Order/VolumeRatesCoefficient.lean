import Order.VolumeRatesNormalizer

/-! The polygon predicate and the two selection factors are compared
before invoking any separation or disjointness of an active channel. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {C A D : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

lemma Scene.polygon_iff (s : Scene a j p q z e b C A f) (d : Data a U j p q) :
    (∀ x ∈ down p A, x.1 ∈ polygon a j p (Volume.view a j p z C f)) ↔
    ∀ x ∈ down q (act e A), x.1 ∈ polygon a j q
      (Volume.view a j q (e z) (act e C) (twist a j e b f)) := by
  have eq (x) (hx : x ∈ A) := polygon_image s.orient s.src s.dst
    d.left.pos Finset.subset_union_left s.label (Finset.mem_union_right _ hx)
  constructor
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := down_act_cases hx
    exact (eq y hy).mpr (h _ (Finset.mem_image_of_mem (Swap.End.rep p) hy))
  intro h x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (eq y hy).mp (h _ (down_act_mem e q hy))

private def product (r : Run) (j : ℕ) (p : Period) (t : ℝ) (ν : Channel) (D A : Cloud) :=
  r.a.κ*r.a.β*r.old j p ν A * r.cutoff j (r.Zn j p ν) * r.refill j p ν D *
    r.gamma j p ν A * Real.exp (r.localH j p ν D -
      t*(r.exitRate j p (ν.2.1 ∪ A) - r.exitRate j p (ν.2.1 ∪ D)))

private lemma coeff_id (U : Correction) (h : Placed p z C) (lab : f ∈ labels a j C)
    (D A : Cloud) (t : ℝ) :
    let r := run a U
    let ν := Volume.view a j p z C f
    r.coeff j p z t (down p C) (down p D) (repLabel a j p f) (down p A) id =
      if ∀ x ∈ down p A, x.1 ∈ polygon a j p ν then product r j p t ν (down p D) (down p A)
      else 0 := by
  intro r ν
  have pad : (fun i => if i ∈ r.band j then p.wrap (id (repLabel a j p f i)) else 0) =
      repLabel a j p f := by
    funext i
    by_cases hi : i ∈ band a j
    · obtain ⟨x,hx,e⟩ := (h.repLabel_mem lab).2.1 i hi
      rw [ite_eq_left (show i ∈ r.band j from hi),id_eq,e,Swap.wrap_id (down_dom _ _ x hx)]
    rw [ite_eq_right (show i ∉ r.band j from hi),(h.repLabel_mem lab).2.2 i hi]
  simp only [Run.coeff,Swap.move_id (down_dom p C),Swap.move_id (down_dom p D),pad]
  rfl

private lemma product_eq (d : Data a U j p q) (s : Scene a j p q z e b C A f)
    (u : Scene a j p q z e b C D f) (t : ℝ) :
    let r := run a U
    product r j p t (Volume.view a j p z C f) (down p D) (down p A) =
      product r j q t (Volume.view a j q (e z) (act e C) (twist a j e b f))
        (down q (act e D)) (down q (act e A)) := by
  intro r
  have old := old_eq d s.orient s.src s.dst s.label
  have zn := zn_match d s.orient s.hz s.hw (Aligned.sub s.hp Finset.subset_union_left)
    (Aligned.sub s.hq Finset.subset_union_left) s.label
  rw [product,product,← old,← u.refill_eq d,zn]
  by_cases oa : (run a U).old j p (Volume.view a j p z C f) (down p A) = 0
  · rw [oa]; simp only [mul_zero,zero_mul]
  by_cases fd : (run a U).refill j p (Volume.view a j p z C f) (down p D) = 0
  · rw [fd]; simp only [mul_zero,zero_mul]
  have sa := s.of_old d oa
  have sd := u.of_refill d fd
  rw [sa.gamma_eq d,sd.localH_eq d]
  exact congrArg₂ (fun x y : ℝ => x*y) rfl (congrArg Real.exp
    (congrArg₂ (fun x y : ℝ => x-t*y) rfl (sa.time_eq sd d)))

lemma coeff_central (d : Data a U j p q) (he : handed e b)
    (hz : z ∈ p.domain) (hw : e z ∈ q.domain)
    (hp : room p z (C ∪ D ∪ A)) (hq : room q z (C ∪ D ∪ A))
    (lab : f ∈ labels a j C) (t : ℝ) :
    let r := run a U
    r.coeff j p z t (down p C) (down p D) (repLabel a j p f) (down p A) id =
      r.coeff j q (e z) t (down q (act e C)) (down q (act e D))
        (repLabel a j q (twist a j e b f)) (down q (act e A)) id := by
  intro r
  have sub : C ∪ A ⊆ C ∪ D ∪ A :=
    Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  have s : Scene a j p q z e b C A f := ⟨he,hz,hw,Aligned.sub hp sub,Aligned.sub hq sub,lab⟩
  have u : Scene a j p q z e b C D f := ⟨he,hz,hw,Aligned.sub hp Finset.subset_union_left,
    Aligned.sub hq Finset.subset_union_left,lab⟩
  have pc := s.src.sub (C := C) Finset.subset_union_left
  have qc := s.dst.sub (act_sub e (show C ⊆ C ∪ A from Finset.subset_union_left))
  rw [coeff_id U pc lab,coeff_id U qc (twist_label e b lab)]
  exact if_congr (s.polygon_iff d) (product_eq d s u t) rfl

end Orient.Evo.Volume.Rates
