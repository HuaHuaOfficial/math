import ReceiverCyclic
import AstraOrderCut
import AstraOrderEmbedding

/-! Identify the above complex old CM datum with the *full integer ring*
of the very cut field on which the quadratic Kummer receiver lives.
There is no class-field-theory input to the identification. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraSelmer AstraQuadraticOrder NumberField
open scoped Classical

variable {p N T : ℕ} {χ : Quad ℚ} {m : ℚ}
variable {A : Type} [CommRing A]

structure Oriented (A : Type) [CommRing A] (f : Form p N) where
  root : A
  discr : (2 * root + f.b)^2 = -(p : A)
  coords : ∀ x : A, ∃ a b : ℤ, x = (a:A) + b * root
  i : A →+* ℂ
  inj : Function.Injective i
  at_root : i root = f.w
  eval : ∀ (B : Type) [CommRing B] (z : B), z^2 + f.b*z + N*f.c = 0 →
    ∃ h : A →+* B, h root = z

theorem oriented_exists [hp : Fact p.Prime] (f : Form p N) (hp' : p%4 = 3)
    [IsDomain A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    {r w : A} (hr : r^2 = -(p:A)) (hw : 2*w = 1+r) :
    Nonempty (Oriented A f) := by
  have odd : Odd f.b := by
    apply Nat.odd_iff.mpr
    by_contra hn
    obtain ⟨t,ht⟩ : 2 ∣ f.b := by omega
    have h := f.discr
    rw [ht,mul_pow] at h
    have : 4 ∣ p := ⟨N*f.c-t^2,by rw [show 4*N*f.c = 4*(N*f.c) by ring] at h;omega⟩
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℤ, (f.b:ℤ)+1=2*k :=
    ⟨((f.b:ℤ)+1)/2,by have := Nat.odd_iff.mp odd;omega⟩
  obtain ⟨h,hh⟩ : ∃ h : ℤ, (p:ℤ)+1=4*h := ⟨((p:ℤ)+1)/4,by omega⟩
  have hs : h = k-k^2 + N*f.c := by
    have hdis : (f.b:ℤ)^2+p=4*N*f.c := by exact_mod_cast f.discr
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination -hh + hdis - (2*k + (f.b:ℤ) - 1)*hk
  have hev (B : Type) [CommRing B] (z : B) (hz : z^2+f.b*z+N*f.c=0) :
      ∃ g : A →+* B, g (w-k) = z := by
    have hk' : (f.b:B)+1=2*(k:B) := by simpa using congrArg (Int.castRingHom B) hk
    have hz' : (z+(k:B))^2=z+k-(h:B) := by
      rw [hs]
      push_cast
      linear_combination hz - z*hk'
    obtain ⟨g,hg⟩ := evaluation hp.out hr hw hh hz'
    exact ⟨g,by rw [map_sub,map_intCast,hg,add_sub_cancel_right]⟩
  obtain ⟨i,hi⟩ := hev ℂ f.w f.quadratic
  refine ⟨⟨w-k,?_,?_,i,eval_injective hp.out hr i,hi,hev⟩⟩
  · have h₁ : (f.b:A)+1=2*(k:A) := by exact_mod_cast hk
    rw [show 2*(w-k)+(f.b:A) = r by linear_combination hw + h₁]
    exact hr
  intro x
  obtain ⟨a,b,hx⟩ := omega_coords hp.out hr hw x
  exact ⟨a+b*k,b,by rw [hx];push_cast;ring⟩

theorem actual_order [hp : Fact p.Prime] (f : Form p N) (hc : CompanionData T m p χ) :
    Nonempty (Oriented (𝓞 (cutField χ)) f) := by
  have cut := hc.2.2.2.2.1
  have hm := hc.2.1
  let := cut_number_field cut
  let := quadratic_order (cut_degree cut)
  obtain ⟨a,ha⟩ := cut_root cut
  obtain ⟨r,w,_,hr,hw⟩ := integral_pair (by omega : p%4=3) ha
  exact oriented_exists f (by omega) hr hw

namespace Oriented
variable {f : Form p N} (o : Oriented A f)

theorem image (z : ℂ) : z ∈ o.i.range ↔ z ∈ (f.lat 1).range := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,b,rfl⟩ := o.coords x
    exact ⟨(a,b),by simp [o.at_root]⟩
  rintro ⟨⟨a,b⟩,rfl⟩
  exact ⟨(a:A)+b*o.root,by simp [o.at_root]⟩

theorem level_projection [Fact p.Prime] :
    ∃ e : A →+* ZMod N, Function.Surjective e ∧ e o.root = 0 ∧
      ∀ x, e x = 0 ↔ o.i x ∈ (f.lat N).range := by
  obtain ⟨e,he⟩ := o.eval (ZMod N) 0 (by simp)
  refine ⟨e,?_,he,?_⟩
  · intro x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨n,map_intCast _ _⟩
  intro x
  obtain ⟨a,b,rfl⟩ := o.coords x
  simp only [map_add,map_mul,map_intCast,o.at_root,he,mul_zero,add_zero,
    CharP.intCast_eq_zero_iff (ZMod N) N]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(u,b),by simp⟩
  rintro ⟨⟨u,v⟩,h⟩
  have h₁ : f.lat 1 (N*u,v) = f.lat 1 (a,b) := by simpa using h
  have h₂ := congrArg Prod.fst (f.lat_injective Nat.one_pos h₁)
  exact ⟨u,h₂.symm⟩

end Oriented
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.actual_order
#print axioms DotsCurve.Center.Receiver.CM.Oriented.image
#print axioms DotsCurve.Center.Receiver.CM.Oriented.level_projection