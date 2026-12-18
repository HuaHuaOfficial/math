import DotsCMOrder

/-! CP346. The two inverse orientations giving the same dyadic
digit within ONE ideal class are related by a true p-edge.  This is
not an assertion that arbitrary distinct classes have the same edge.
The level remains N; the new prime is the ramified prime p, not one
of the good auxiliary primes used for the torsion cap. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Ideal
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]} {I : Ideal A} {u : U n}

def rootMinus (o:Oriented A f) : A := 2*o.root+f.b

theorem rootMinus_sq (o:Oriented A f) : rootMinus o * rootMinus o= -(p:A) := by
  rw [←sq];exact o.discr

theorem rootMinus_conj (o:Oriented A f) : o.twin (rootMinus o)= -rootMinus o := by
  rw [rootMinus,map_add,map_mul,map_ofNat,o.twin_root,map_natCast]
  ring

theorem rootMinus_twisted (D:Fibre e o n) (u:U n) :
    scale (rootMinus o) (D.orbit I u) ≤ D.orbit I (-u) := by
  rintro _ ⟨x,hx,rfl⟩
  have he : D.r (rootMinus o) = -D.l (rootMinus o) := by
    rw [D.left_eq,D.right_eq,RingHom.comp_apply,RingHom.comp_apply,
      RingHom.comp_apply,rootMinus_conj,map_neg,map_neg]
  obtain ⟨hi,hx'⟩ := (D.mem_left _ _).mp hx
  change rootMinus o * x ∈ D.orbit I (-u)
  refine (D.mem_left _ _).mpr ⟨I.mul_mem_left _ hi,?_⟩
  simp only [map_mul,he,hx',Units.val_neg]
  ring

theorem rootMinus_step (D:Fibre e o n) (u:U n) :
    scale (p:A) (D.orbit I u) ≤ scale (rootMinus o) (D.orbit I (-u)) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨-(rootMinus o*x),AddSubgroup.neg_mem _ (rootMinus_twisted D u ⟨x,hx,rfl⟩),?_⟩
  change rootMinus o * -(rootMinus o*x)=(p:A)*x
  rw [mul_neg,←mul_assoc,rootMinus_sq,neg_mul,neg_neg]

variable [CharZero A] [Fact p.Prime]

theorem rootMinus_ne (o:Oriented A f) : rootMinus o≠0 := by
  intro h
  have hp : (p:A)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have he := rootMinus_sq o
  rw [h,zero_mul] at he
  exact hp (neg_eq_zero.mp he.symm)

omit [Fact p.Prime] in
theorem rootMinus_unit (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1) (o:Oriented A f) :
    ¬ IsUnit (rootMinus o) := by
  intro h
  have hh := rootMinus_sq o
  have ht : (↑(p+1:ℕ):A)=0 := by
    rw [Nat.cast_add,Nat.cast_one]
    obtain h'|h' := hu _ h <;> rw [h'] at hh <;> linear_combination hh
  exact Nat.succ_ne_zero p (Nat.cast_eq_zero.mp ht)

variable [IsDedekindDomain A]

omit [Fact p.Prime] in
theorem rootMinus_strict (D:Fibre e o n) (u:U n)
    (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (hi : Clean I 2) (hn:I ≠ 0) :
    scale (rootMinus o) (D.orbit I u) < D.orbit I (-u) := by
  refine lt_of_le_of_ne (rootMinus_twisted D u) ?_
  intro he
  have h := congrArg (fun H:AddSubgroup A => span (H:Set A)) he
  rw [scale_span,D.span_orbit hi,D.span_orbit hi] at h
  have ht : span ({rootMinus o}:Set A) = 1 :=
    mul_right_cancel₀ hn (h.trans (one_mul I).symm)
  exact rootMinus_unit hu o (Ideal.span_singleton_eq_top.mp (ht.trans Ideal.one_eq_top))

theorem rootMinus_bracket (D:Fibre e o n) (u:U n)
    (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (hi : Clean I 2) (hn:I ≠ 0) :
    scale (p:A) (D.orbit I u) < scale (rootMinus o) (D.orbit I (-u)) ∧
    scale (rootMinus o) (D.orbit I (-u)) < D.orbit I u := by
  refine ⟨lt_of_le_of_ne (rootMinus_step D u) ?_,by
    simpa only [neg_neg] using rootMinus_strict D (-u) hu hi hn⟩
  intro hh
  apply (rootMinus_strict D u hu hi hn).not_ge
  intro x hx
  have hx' : rootMinus o*x∈scale (rootMinus o) (D.orbit I (-u)) := ⟨x,hx,rfl⟩
  rw [←hh] at hx'
  obtain ⟨y,hy,he⟩ := hx'
  refine ⟨-y,AddSubgroup.neg_mem _ hy,mul_left_cancel₀ (rootMinus_ne o) ?_⟩
  change rootMinus o*(rootMinus o* -y)=rootMinus o*x
  rw [←mul_assoc,rootMinus_sq,neg_mul_neg]
  exact he

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.rootMinus_sq
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.rootMinus_twisted
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.rootMinus_strict
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.rootMinus_bracket
end

/-! CP347. The intermediate line can be normalized using only integral
shears preserving the old N-marking. In particular the adapted generator
is changed by a multiple of 2N², never a rational approximation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate
open scoped Classical
variable {A : Type} [CommRing A] {H J:AddSubgroup A} {p:ℕ}
    {y w : A}

theorem Runs.swap (h : Runs H y w) : Runs H w y := by
  refine Runs.mk h.second h.first ?_
  intro x hx
  obtain ⟨i,j,rfl⟩ := (h x).mp hx
  exact ⟨j,i,add_comm ..⟩

theorem Runs.span_in (h : Runs H y w) (hy : y∈J) (hw : w∈J) : H≤J := by
  intro x hx
  obtain ⟨i,j,rfl⟩ := (h x).mp hx
  rw [←zsmul_eq_mul,←zsmul_eq_mul]
  exact J.add_mem (J.zsmul_mem hy _) (J.zsmul_mem hw _)

theorem scale_step {M : AddSubgroup A} {a:ℤ} (h : (p:ℤ)∣a) (hy : y∈M) :
    (a:A)*y ∈ scale (p:A) M := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨b • y,M.zsmul_mem hy _,?_⟩
  change (p:A)*(b • y)=_
  rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,mul_assoc]

variable [Fact p.Prime]

theorem solve_mod {a c:ℤ} (hc : (c:ZMod p)≠0) : ∃ k:ℤ,(p:ℤ)∣a-k*c := by
  let d := (a:ZMod p)/c
  refine ⟨d.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hc).symm

theorem step_dvd (hp : scale (p:A) H ≤ J) (hy : y∈H) (hn : y∉J)
    {i:ℤ} (hi : (i:A)*y∈J) : (p:ℤ)∣i := by
  by_contra h
  obtain ⟨a,ha⟩ := solve_mod (a:=1)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp h)
  have ht := J.add_mem (hp (scale_step ha hy)) (J.zsmul_mem hi a)
  apply hn
  rw [zsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_one] at ht
  convert ht using 1
  ring

theorem adjust (h : Runs H y w) (hp : scale (p:A) H < J) (hj : J < H) (hn : y∉J)
    {c:ℤ} (hc : (c:ZMod p)≠0) : ∃ k:ℤ, w+(↑(k*c):A)*y∈J := by
  obtain ⟨x,hx,hx'⟩ : ∃x∈J,x∉scale (p:A) H :=
    Set.not_subset.mp (show ¬(J:Set A) ⊆ scale (p:A) H from hp.not_ge)
  obtain ⟨i,j,rfl⟩ := (h x).mp (hj.le hx)
  have ht : (j:ZMod p)≠0 := by
    intro hj
    have he := scale_step ((ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp hj) h.second
    have hi : (i:A)*y∈J := by simpa only [add_sub_cancel_right] using J.sub_mem hx (hp.le he)
    exact hx' (AddSubgroup.add_mem _ (scale_step (step_dvd hp.le h.first hn hi) h.first) he)
  have hjc : ((c*j:ℤ):ZMod p)≠0 := by rw [Int.cast_mul]; exact mul_ne_zero hc ht
  obtain ⟨k,hk⟩ := solve_mod (a:=i) hjc
  let u := w + (↑(k*c):A)*y
  have hu : u∈H := (h.shear _).second
  refine ⟨k,?_⟩
  by_contra hn'
  have hm : (j:A)*u∈J := by
    have hv := J.sub_mem hx (hp.le (scale_step hk h.first))
    convert hv using 1
    dsimp [u];push_cast;ring
  exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd j p).mpr (step_dvd hp.le hu hn' hm))

theorem aligned (h : Runs H y w) (hp : scale (p:A) H ≤ J) (hj : J ≤ H)
    (hn : y∉J) (hw : w∈J) : Runs J ((p:A)*y) w := by
  refine Runs.mk (hp ⟨y,h.first,rfl⟩) hw ?_
  intro x hx
  obtain ⟨i,j,rfl⟩ := (h x).mp (hj hx)
  have hi : (i:A)*y∈J := by
    have hw' : (j:A)*w∈J := by rw [←zsmul_eq_mul];exact J.zsmul_mem hw _
    simpa only [add_sub_cancel_right] using J.sub_mem hx hw'
  obtain ⟨c,rfl⟩ := step_dvd hp h.first hn hi
  exact ⟨c,j,by push_cast;ring⟩

theorem index_prime (h : Runs H y w) (hp : scale (p:A) H ≤ J)
    (hn : y∉J) (hw : w∈J) (x:A) (hx:x∈H) :
    ∃! t:ZMod p, x-(t.val:A)*y∈J := by
  obtain ⟨i,j,rfl⟩ := (h x).mp hx
  have test (t:ZMod p) : (i:A)*y+(j:A)*w-(t.val:A)*y∈J ↔ (i:ZMod p)=t := by
    rw [show (i:A)*y+(j:A)*w-(t.val:A)*y=(↑(i-t.val:ℤ):A)*y+(j:A)*w by
      push_cast;ring]
    have hj : (j:A)*w∈J := by rw [←zsmul_eq_mul];exact J.zsmul_mem hw _
    have he : (p:ℤ)∣i-t.val ↔ (i:ZMod p)=t := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
        ZMod.natCast_zmod_val,sub_eq_zero]
    refine ⟨fun ha => he.mp (step_dvd hp h.first hn ?_), fun ha =>
      J.add_mem (hp (scale_step (he.mpr ha) h.first)) hj⟩
    simpa only [add_sub_cancel_right] using J.sub_mem ha hj
  exact ⟨i,(test _).mpr rfl,fun t ht => ((test t).mp ht).symm⟩

theorem adapted (h : Runs H y w) (hp : scale (p:A) H < J) (hj : J < H)
    {c:ℤ} (hc : (c:ZMod p)≠0) :
    ∃ a k : ℤ, let v:=y+(a:A)*w; let w':=w+(↑(k*c):A)*v;
                v∉J ∧ Runs H v w' ∧ Runs J ((p:A)*v) w' ∧
                ∀ x∈H, ∃! t:ZMod p, x-(t.val:A)*v∈J := by
  obtain ⟨a,ha⟩ : ∃ a:ℤ, y+(a:A)*w∉J := by
    by_contra! hn
    have hy : y∈J := by simpa using hn 0
    have hw : w∈J := by simpa only [Int.cast_one,one_mul,add_sub_cancel_left] using J.sub_mem (hn 1) hy
    exact hj.not_ge (h.span_in hy hw)
  have hv := (h.swap.shear a).swap
  obtain ⟨k,hk⟩ := adjust hv hp hj ha hc
  have hw := hv.shear (k*c)
  exact ⟨a,k,ha,hw,aligned hw hp.le hj.le ha hk,index_prime hw hp.le ha hk⟩

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.index_prime
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.adapted
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.adjust
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.aligned
end