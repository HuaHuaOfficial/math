import DotsCrossHRead
import DotsCMValues

/-! Simultaneous genuine evaluation at every tame translate and at its
last dyadic twin. Use the group law of the actual three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center.Receiver
open CM CM.AxisPair CM.Tate CM.Velu CM.Dyadic
open CM.QSeries (qt qt_small Allow pointChange effective)
open CM.Return.Landing (Model)
open UpperHalfPlane
open G5.AstraFrob (AA)
open scoped Classical nonZeroDivisors

section
variable {A:Type} [CommRing A] [IsDedekindDomain A] {n:ℕ}
    (τ:ℕ → CM.Disk A (n+1) ≃ CM.Disk A (n+1)) (L:ℕ→ℤ)
    {G H:Type} [AddCommGroup G] [AddCommGroup H]

def changePoints (Y:CM.Disk A (n+1) → G) : List ℕ → CM.Disk A (n+1) → G
  | [],d => Y d - Y (CM.QSeries.Jet.twin n d)
  | r :: rs,d => r • changePoints Y rs d - L r • changePoints Y rs ((τ r).symm d)

theorem change_map (h:G→+H) (Y:CM.Disk A (n+1) → G) (rs:List ℕ) (j:CM.Disk A (n+1)) :
    h (changePoints τ L Y rs j)=changePoints τ L (h ∘ Y) rs j := by
  induction rs generalizing j with
  | nil => simp only [changePoints,map_sub,Function.comp_apply]
  | cons r rs ih => rw [changePoints,changePoints,map_sub,map_nsmul,map_zsmul,ih,ih]

end

namespace ComplexFrame
variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]}
    {π : A →+* ZMod N} {I : Ideal A} {D : Fibre e o n} {u : U n}
    {y w v : A} {z : ℍ} {ιc : AA →+* ℂ} {s : List ℕ}
    {α β : ℚ} (F:ComplexFrame α β) {b : ℕ → ℤ} {M : Model} {c : ℂ}
    [NeZero N] [CharZero A]

theorem evaluate [IsDomain A] {hN : 1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h : F.Param M hN b c) (ha : Safe D N M) (hd : 2∣N) (hI : Clean I N)
    (hf : Flush π I w) (hH : Runs (D.orbit I u) y w)
    (hL : Runs (level π (D.orbit I u)) ((N:A)*y) w) (hu : IsUnit (π y))
    (hw : o.i w≠0) (hz : o.i y=o.i w*(z:ℂ)) (hfans : Fans π)
    (hs : From N s) (hnd : s.Nodup)
    (ht : AlgebraicAt ιc (D.marked π (branch π s * I) u)) :
    Triad.plain ιc α β (Triad.read ιc M α β (D.marked π (branch π s * I) u)) =
      F.periodMap (c*Series.eichlerDisk (E α β) N b ((qt z)^s.prod)) := by
  obtain ⟨h₁,h₂⟩ := translate_both hI hf hH hL hu hfans hs hnd
  have hx : o.i ((s.prod:A)*y) = o.i w*(multiple z s.prod hs.odd:ℂ) := by
    change _=o.i w*((s.prod:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  obtain ⟨h₃,h₄⟩ := twins hN h₁ h₂ hw hx
  rw [←qt_multiple z s.prod hs.odd]
  exact (F.read_at hα hβ hab h ht h₄ (ha (hs.clean (hI.smaller hd) π) h₃)).2

section
variable [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {S : DyadicAt p π} {D : Fibre S.e o (n+1)} {R : Reps A N q}
    {j j' : CM.Disk A (n+1)}

theorem values {hN : 1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h : F.Param M hN b c) (ha : Safe D N M) (hd : 2∣N)
    (hfans : Fans π) (ht : ∀j, AlgebraicAt ιc (D.genuine π R j))
    (hf : Fits D (R.rep j.1).val j.2 y v)
    (hZ : o.i y=o.i (2*v)*(z:ℂ))
    (hs : From N s) (hnd : s.Nodup) (hj : Align D π R j j' s) :
    Triad.plain ιc α β (Triad.read ιc M α β (D.genuine π R j')) =
      F.periodMap (c*Series.eichlerDisk (E α β) N b ((qt z)^s.prod)) ∧
    Triad.plain ιc α β (Triad.read ιc M α β (D.genuine π R (CM.QSeries.Jet.twin n j'))) =
      F.periodMap (c*Series.eichlerDisk (E α β) N b (-((qt z)^s.prod))) := by
  have ht₀ := ht j'
  have ht₁ := ht (CM.QSeries.Jet.twin n j')
  rw [hj.point] at ht₀
  rw [hj.twin] at ht₁
  rw [hj.point,hj.twin]
  have hw := det_ne hf.pos
  refine ⟨F.evaluate hα hβ hab h ha hd (R.hN _) hf.all hf.H hf.L hf.unit hw hZ hfans hs hnd ht₀,?_⟩
  have hu : IsUnit (π (y+v)) := by rw [map_add,hf.ker,add_zero];exact hf.unit
  have hz : o.i (y+v)=o.i (2*v)*(halfTurn z:ℂ) := by
    change _=o.i (2*v)*((z:ℂ)+1/2)
    rw [map_add,hZ,map_mul,map_ofNat];ring
  have he := F.evaluate hα hβ hab h ha hd (R.hN _) hf.all hf.H' hf.L' hu hw hz hfans hs hnd ht₁
  rwa [qt_halfTurn,hs.odd.neg_pow] at he

variable {τ : ℕ → CM.Disk A (n+1) ≃ CM.Disk A (n+1)}

theorem changed {hN : 1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h : F.Param M hN b c) (ha : Safe D N M) (hd : 2∣N)
    (hfans : Fans π) (ht : ∀j, AlgebraicAt ιc (D.genuine π R j))
    (hf : Fits D (R.rep j.1).val j.2 y v)
    (hZ : o.i y=o.i (2*v)*(z:ℂ))
    (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1) (hτ : Acts D π R τ)
    (rs : List ℕ) (hs : From N (rs++s)) (hn : (rs++s).Nodup)
    (hj : Align D π R j j' s) :
    Triad.plain ιc α β (changePoints τ b (Triad.read ιc M α β ∘ D.genuine π R) rs j') =
        pointChange (fun t => F.periodMap (c*Series.eichlerDisk (E α β) N b t)) b rs ((qt z)^s.prod) := by
  induction rs generalizing s j' with
  | nil =>
    rw [List.nil_append] at hs hn
    obtain ⟨h₀,h₁⟩ := F.values hα hβ hab h ha hd hfans ht hf hZ hs hn hj
    rw [changePoints,pointChange,map_sub,Function.comp_apply,Function.comp_apply,h₀,h₁]
  | cons r rs ih =>
    rw [List.cons_append] at hs hn
    have he : (rs++r::s).Perm (r::(rs++s)) := List.perm_middle
    have hp : From N (rs++r::s) := fun x hx => hs x (he.mem_iff.mp hx)
    have hr := hs r List.mem_cons_self
    rw [changePoints,pointChange,map_sub,map_nsmul,map_zsmul,
      ih hs.tail (List.nodup_cons.mp hn).2 hj,
      ih hp (he.nodup_iff.mpr hn) (hj.extend hτ hd hu hr),
      List.prod_cons,mul_comm r s.prod,pow_mul]


end
end ComplexFrame
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.change_map
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.evaluate
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.values
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.changed
