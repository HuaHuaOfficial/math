import DotsCMLanding
import DotsCMSeries
import DotsCMLifts
import DotsKummerHeckeLift

/-! CP318. The actual double j model of the old and new cyclic pairs.
Using one complex uniformization and one level-N identity on the upper
half plane, prove the geometric Hecke sum on the specific algebraic
tables. The identity, and non-base-point property at the old table, are
explicit requirements; no arithmetic trace relation is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Return.Landing
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage WeierstrassCurve
open Velu QSeries UpperHalfPlane
open scoped Classical

def jj (z : ℍ) := (ModularForm.E₄ z)^3 / ModularForm.discriminant z

def otherZ {N : ℕ} (hN : 1<N) (z : ℍ) : ℍ :=
  ⟨(N:ℂ)*z,by
    rw [←Complex.ofReal_natCast,Complex.im_ofReal_mul]
    exact mul_pos (by exact_mod_cast (show 0<N by omega)) z.im_pos⟩

def bothJ {N : ℕ} (hN : 1<N) (z : ℍ) : Fin 2 → ℂ := ![jj z,jj (otherZ hN z)]

def periods (L : PeriodPair) (w z : ℂ) (N : ℕ) : Prop :=
  ∀ x : ℂ, x∈L.lattice ↔ ∃ a b:ℤ, x=w*(a*z+b/(N:ℂ))

variable {L D : PeriodPair} {u v : ℂ} {ιc : AA →+* ℂ} {N q : ℕ} {T : Tables ιc N}
variable {m : ℚ} {b : ℕ → ℤ} {M : Model}
    {U : ℂ →+ Points (m:ℂ)} {c : ℂ}

theorem jr_chart (A : DotsCM.Analytic.Frame ιc L u v)
    (C : Chart L.lattice.toAddSubgroup) : ιc (jr A.μ)=jj C.z := by
  have hh := jr_cusp A
  rw [map_inv₀,chart C] at hh
  rw [←inv_inv (ιc (jr A.μ)),hh,inv_div]
  rfl

theorem shaped (hN : 1<N) (z : ℍ) (w : ℂ) (hw : w≠0)
    (ht : periods T.src w z 1) (hb : periods T.tgt w z N) :
    ιc ∘ js T = bothJ hN z := by
  let C : Chart T.src.lattice.toAddSubgroup :=
    ⟨w,z,hw,fun x => by simpa only [Nat.cast_one,div_one] using! ht x⟩
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  let B : Chart T.tgt.lattice.toAddSubgroup :=
    ⟨w/N,otherZ hN z,div_ne_zero hw hn,fun x => by
      change x∈T.tgt.lattice ↔ _
      rw [hb]
      refine exists_congr (fun a => exists_congr (fun b => ?_))
      change x=w*(a*(z:ℂ)+b/(N:ℂ)) ↔ x=w/N*(a*((N:ℂ)*z)+b)
      rw [show w*(a*(z:ℂ)+b/(N:ℂ)) = w/N*(a*((N:ℂ)*z)+b) by field_simp]⟩
  funext i
  fin_cases i
  · exact jr_chart T.top C
  · exact jr_chart T.bot B

theorem legacy (hN : 1<N) (T : Tables ιc N) :
    ∃ z : ℍ, ιc ∘ js T = bothJ hN z := by
  obtain ⟨C,hC⟩ := oriented_chart T hN
  refine ⟨C.z,shaped hN C.z C.w C.nw ?_ hC⟩
  intro x
  simpa only [Nat.cast_one,div_one] using! C.mem x

section
variable [Fact q.Prime]
def newZ (q : ℕ) [Fact q.Prime] (z : ℍ) (i : Option (Fin q)) : ℍ :=
  ⟨branch q z i,branch_pos z i⟩

def newW (w : ℂ) : Option (Fin q) → ℂ
  | none => w/q
  | some _ => w

theorem update {n : ℕ} (hn : ¬q∣n) {w : ℂ} {z : ℍ} (i : Option (Fin q))
    (hc : periods L w z n) (he : Lift L D (branchRep w z i)) :
    periods D (newW w i) (newZ q z i) n := by
  cases i with
  | none => rw [branchRep_none] at he; exact Velu.lift_none hn hc he
  | some j => rw [branchRep_some] at he; exact Velu.lift_some hn hc j he

theorem matched (hN : 1<N) (hq : 2<q) (hn : ¬q∣N) (T : Tables ιc N) :
    ∃ (z : ℍ) (e : Option (ZMod q) ≃ Option (Fin q)),
      ιc ∘ js T = bothJ hN z ∧
      ∀ l, ιc ∘ js (raised T hq hn l)=bothJ hN (newZ q z (e l)) := by
  obtain ⟨C,hC⟩ := oriented_chart T hN
  obtain ⟨e,he⟩ := shared T hn C
  have ht : periods T.src C.w C.z 1 := by
    intro x;simpa only [Nat.cast_one,div_one] using! C.mem x
  have hb : periods T.tgt C.w C.z N := hC
  have hz : ¬q∣1 := (Fact.out : q.Prime).not_dvd_one
  refine ⟨C.z,e,shaped hN C.z C.w C.nw ht hb,fun l =>
    shaped hN _ _ ?_ (update hz (e l) ht (he l).1) (update hn (e l) hb (he l).2)⟩
  cases e l
  · exact div_ne_zero C.nw (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  · exact C.nw

end

/-- One actual analytic identity, not a special-value or trace assumption. -/
def Param (M : Model) (m : ℚ) {N : ℕ} (hN : 1<N) (b : ℕ → ℤ)
    (U : ℂ →+ Points (m:ℂ)) (c : ℂ) : Prop :=
  ∀ z : ℍ, let v := coords M (bothJ hN z)
    (leg (m:ℂ)).Equation v ∧
    ((leg (m:ℂ)).Nonsingular v → toPoint (v:=(m:ℂ)) v = U (c*eichler m N b z))

theorem param_eq {hN : 1<N} (h : Param M m hN b U c) (T : Tables ιc N) :
    (leg (ι ℚ m)).Equation (coords M (js T)) := by
  obtain ⟨z,hz⟩ := legacy hN T
  rw [←Projective.map_equation _ (f:=ιc) ιc.injective,leg_map _ _ (show ιc (ι ℚ m)=(m:ℂ)
    from map_ratCast ιc m),coords_map,hz]
  exact (h z).1

theorem param_image {hN : 1<N} {z : ℍ}
    (h : Param M m hN b U c) (hz : ιc ∘ js T=bothJ hN z) (hr : Regular M m T) :
    pointHom ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)
      (image M m T) = U (c*eichler m N b z) := by
  obtain ⟨hr',he⟩ := project_map ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m) hr
  rw [coords_map,hz] at hr' he
  exact he.symm.trans ((h z).2 hr')

theorem geometric {hN : 1<N} [Fact q.Prime] (hq : 2<q) (hn : ¬q∣N)
    (h : Param M m hN b U c) (hb : Allow N b)
    (hr : Regular M m T) (hs : ∀ l, Regular M m (raised T hq hn l)) :
    (∑ l, image M m (raised T hq hn l)) = pointTrace m q • image M m T := by
  obtain ⟨z,e,hz,he⟩ := matched hN hq hn T
  let g := pointHom ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)
  have hg : Function.Injective g := onPoints_injective ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)
  apply hg
  rw [map_sum,map_zsmul]
  refine (Finset.sum_congr rfl (fun l _ => param_image h (he l) (hs l))).trans ?_
  rw [show g (image M m T)=_ from param_image h hz hr]
  exact (e.sum_comp (fun i => U (c*eichler m N b (branch q z i)))).trans
    (hecke_image U c m hb hn z)

end DotsCurve.Center.Receiver.CM.Return.Landing
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.matched
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.param_eq
#print axioms DotsCurve.Center.Receiver.CM.Return.Landing.geometric
end
