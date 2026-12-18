import DotsCMRead
import ReceiverTubeLift

/-! CP337. On the true CM disk, simultaneously read the level pair at the
original point, its last dyadic translate, and every squarefree tame
selection. No bijection on unlabelled points is substituted for the
individual chain of ideal multiplications. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Filter Return Return.Landing
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open QSeries

variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]}
    {π : A →+* ZMod N} {I : Ideal A} {D : Fibre e o n} {u : U n}
    {y w v : A} {z : ℍ} {ιc : AA →+* ℂ} {s : List ℕ}
    {m : ℚ} {b : ℕ → ℤ} {M : Model} {V : ℂ →+ Points (m:ℂ)} {c : ℂ}

def Safe (D : Fibre e o n) (N : ℕ) (M : Model) : Prop :=
  ∀ {J : Ideal A} {u : U n} {z : ℍ}, Clean J 2 →
    Shape o (D.orbit J u) z → Landing.chart M N z 2≠0

theorem From.odd (hs : From N s) : Odd s.prod := by
  induction s with
  | nil => simp
  | cons r s ih =>
    rw [List.prod_cons]
    exact (tame_odd (hs _ List.mem_cons_self)).mul (ih hs.tail)

theorem From.dvd (hs : From N s) (hd : s.Nodup) : s.prod∣N := by
  have he : (s.prod:ℤ) ∣ (N:ℤ) :=
    hs.divide hd (fun r hr => by exact_mod_cast (tame_prime (hs r hr)).2)
  exact_mod_cast he

theorem From.clean (hs : From N s) (hI : Clean I 2) (π : A →+* ZMod N) :
    Clean (branch π s * I) 2 := by
  induction s with
  | nil => simpa [branch] using hI
  | cons r s ih =>
    have hr := hs r List.mem_cons_self
    have hp := (tame_prime hr).2
    rw [branch_cons,mul_assoc,twig,dite_eq_left hp]
    exact (clean_odd (tame_odd hr) (Head.part π hp)).mul_left (ih hs.tail)

def multiple (z : ℍ) (r : ℕ) (hr : Odd r) : ℍ :=
  ⟨(r:ℂ)*z,by
    rw [←Complex.ofReal_natCast,Complex.im_ofReal_mul]
    have hp : 0<r := by obtain ⟨k,hk⟩ := hr;omega
    exact mul_pos (by exact_mod_cast hp) z.im_pos⟩

def halfTurn (z : ℍ) : ℍ := ⟨(z:ℂ)+1/2,by simpa using z.im_pos⟩

theorem qt_multiple (z : ℍ) (r : ℕ) (hr : Odd r) :
    qt (multiple z r hr)=(qt z)^r := by
  change Complex.exp (2*Real.pi*Complex.I*((r:ℂ)*z))=(qt z)^r
  rw [qt,←Complex.exp_nat_mul];ring_nf

theorem qt_halfTurn (z : ℍ) : qt (halfTurn z) = -qt z := by
  change Complex.exp (2*Real.pi*Complex.I*((z:ℂ)+1/2)) = -qt z
  rw [show (2:ℂ)*Real.pi*Complex.I*((z:ℂ)+1/2)=
        2*Real.pi*Complex.I*z+Real.pi*Complex.I by ring,Complex.exp_add,Complex.exp_pi_mul_I,
      mul_neg_one]
  rfl

variable [NeZero N] [CharZero A]

theorem evaluate [IsDomain A] {hN : 1<N} (hm : m≠0) (hl : m≠1)
    (h : Param M m hN b V c) (ha : Safe D N M) (hd : 2∣N) (hI : Clean I N)
    (hf : Flush π I w) (hH : Runs (D.orbit I u) y w)
    (hL : Runs (level π (D.orbit I u)) ((N:A)*y) w) (hu : IsUnit (π y))
    (hw : o.i w≠0) (hz : o.i y=o.i w*(z:ℂ)) (hfans : Fans π)
    (hs : From N s) (hnd : s.Nodup)
    (ht : AlgebraicAt ιc (D.marked π (branch π s * I) u)) :
    plain ιc m (read ιc M m (D.marked π (branch π s * I) u)) =
      V (c*eichlerDisk m N b ((qt z)^s.prod)) := by
  obtain ⟨h₁,h₂⟩ := translate_both hI hf hH hL hu hfans hs hnd
  have hx : o.i ((s.prod:A)*y) = o.i w*(multiple z s.prod hs.odd:ℂ) := by
    change _=o.i w*((s.prod:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  obtain ⟨h₃,h₄⟩ := twins hN h₁ h₂ hw hx
  rw [←qt_multiple z s.prod hs.odd]
  exact (read_at hm hl h ht h₄ (ha (hs.clean (hI.smaller hd) π) h₃)).2

section
variable [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {S : DyadicAt p π} {D : Fibre S.e o (n+1)} {R : Reps A N q}
    {j j' : Disk A (n+1)}

theorem values {hN : 1<N} (hm : m≠0) (hl : m≠1)
    (h : Param M m hN b V c) (ha : Safe D N M) (hd : 2∣N)
    (hfans : Fans π) (ht : ∀j, AlgebraicAt ιc (D.genuine π R j))
    (hf : Fits D (R.rep j.1).val j.2 y v)
    (hZ : o.i y=o.i (2*v)*(z:ℂ))
    (hs : From N s) (hnd : s.Nodup) (hj : Align D π R j j' s) :
    plain ιc m (read ιc M m (D.genuine π R j')) =
      V (c*eichlerDisk m N b ((qt z)^s.prod)) ∧
    plain ιc m (read ιc M m (D.genuine π R (Jet.twin n j'))) =
      V (c*eichlerDisk m N b (-((qt z)^s.prod))) := by
  have ht₀ := ht j'
  have ht₁ := ht (Jet.twin n j')
  rw [hj.point] at ht₀
  rw [hj.twin] at ht₁
  rw [hj.point,hj.twin]
  have hw := det_ne hf.pos
  refine ⟨evaluate hm hl h ha hd (R.hN _) hf.all hf.H hf.L hf.unit hw hZ hfans hs hnd ht₀,?_⟩
  have hu : IsUnit (π (y+v)) := by rw [map_add,hf.ker,add_zero];exact hf.unit
  have hz : o.i (y+v)=o.i (2*v)*(halfTurn z:ℂ) := by
    change _=o.i (2*v)*((z:ℂ)+1/2)
    rw [map_add,hZ,map_mul,map_ofNat];ring
  have he := evaluate hm hl h ha hd (R.hN _) hf.all hf.H' hf.L' hu hw hz hfans hs hnd ht₁
  rwa [qt_halfTurn,hs.odd.neg_pow] at he

variable {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}

theorem changed {hN : 1<N} (hm : m≠0) (hl : m≠1)
    (h : Param M m hN b V c) (ha : Safe D N M) (hd : 2∣N)
    (hfans : Fans π) (ht : ∀j, AlgebraicAt ιc (D.genuine π R j))
    (hf : Fits D (R.rep j.1).val j.2 y v)
    (hZ : o.i y=o.i (2*v)*(z:ℂ))
    (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1) (hτ : Acts D π R τ)
    (rs : List ℕ) (hs : From N (rs++s)) (hn : (rs++s).Nodup)
    (hj : Align D π R j j' s) :
    plain ιc m (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) rs j') =
        pointChange (fun t => V (c*eichlerDisk m N b t)) b rs ((qt z)^s.prod) := by
  induction rs generalizing s j' with
  | nil =>
    rw [List.nil_append] at hs hn
    obtain ⟨h₀,h₁⟩ := values hm hl h ha hd hfans ht hf hZ hs hn hj
    rw [Tube.changePoints,pointChange,map_sub,Function.comp_apply,Function.comp_apply,h₀,h₁]
  | cons r rs ih =>
    rw [List.cons_append] at hs hn
    have he : (rs++r::s).Perm (r::(rs++s)) := List.perm_middle
    have hp : From N (rs++r::s) := fun x hx => hs x (he.mem_iff.mp hx)
    have hr := hs r List.mem_cons_self
    rw [Tube.changePoints,pointChange,map_sub,map_nsmul,map_zsmul,
      ih hs.tail (List.nodup_cons.mp hn).2 hj,
      ih hp (he.nodup_iff.mpr hn) (hj.extend hτ hd hu hr),
      List.prod_cons,mul_comm r s.prod,pow_mul]

variable [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {L : PeriodPair} {α β : ℂ} {δ : ℚ}

theorem changed_level (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1) (hτ : Acts D π R τ)
    (E : DotsCM.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    {hN : 1<N} (hm : m≠0) (hl : m≠1)
    (h : Param M m hN b (periodMap E he) ((δ:ℂ)/E.r))
    (hb : Allow N b) (ha : Safe D N M) (ιc : AA →+* ℂ) (j : Disk A (n+1)) :
    ∃ z : ℍ, Shape o (D.orbit (R.rep j.1).val j.2) z ∧
      plain ιc m (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList j) =
        periodMap E he (variableAt E m N 0 (effective N δ) (qt z)) := by
  obtain ⟨y,v,hf⟩ := fits D (J:=R.rep j.1) ho hd (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hf.pos⟩
  have hZ : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hf.pos)).symm
  refine ⟨z,hf.H.shape (det_ne hf.pos) hZ,?_⟩
  have hr : From N ((tame N).toList++[]) := by
    intro r h₀
    simpa using h₀
  have hn : ((tame N).toList++[]).Nodup := by rw [List.append_nil];exact Finset.nodup_toList _
  have hc := changed hm hl h ha hd hfans (all_genuine S ho hd D R ιc)
    hf hZ hu hτ (tame N).toList hr hn (Align.empty j)
  rw [List.prod_nil,pow_one] at hc
  exact hc.trans (point_scaled E he δ hb (NeZero.ne N) hd (qt_small z.im_pos))
end

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.From.clean
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.evaluate
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.values
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.changed
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.changed_level
end