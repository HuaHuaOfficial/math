import ReceiverLocalAugment

/-!
# Ordinary rows without assuming thinness at the second dyadic place

The cyclic address and arithmetic Frobenius are never changed.  The
polynomial 4(2+F+F²) has augmentation 16; subtracting its constant term
is one finite difference.  One factor 16 per *width*, not per exponent,
therefore suffices even when the underlying unramified points are large.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCT.Bank.FiniteRow
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator
open G5.AstraFrob
open scoped Classical
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {K h n e:ℕ} {g:G}
variable {t:G→*Multiplicative (Index h)} {d:Index h→Geom (m:k)}

theorem shift_pull (hc:Shift t ((2:ℕ)^e • d)) (u:Index h) :
    Shift t ((2:ℕ)^e • pull u d):=by
  rw [←map_nsmul]
  intro σ i
  change act (m:k) σ (((2:ℕ)^e • d) (i-u))=((2:ℕ)^e • d) (i+(t σ).toAdd-u)
  rw [hc,show i-u+(t σ).toAdd=i+(t σ).toAdd-u by abel]

def four (a:Index h) (w:Index h→Geom (m:k)) : Index h→Geom (m:k) :=
  (4:ℕ) • (w+w+pull (-a) w+pull (-(a+a)) w)

theorem four_mark (hc:Shift t ((2:ℕ)^e • d)) (g:G) :
    (2:ℕ)^e • four (t g).toAdd d=mark g ∘ ((2:ℕ)^e • d):=by
  unfold four
  rw [smul_comm ((2:ℕ)^e) (4:ℕ), smul_add ((2:ℕ)^e),
    smul_add ((2:ℕ)^e),smul_add ((2:ℕ)^e),
    ←map_nsmul,←map_nsmul]
  funext i
  let w:=(2:ℕ)^e • d
  change (4:ℕ) • (w i+w i+w (i-(-(t g).toAdd))+w (i-(-((t g).toAdd+(t g).toAdd))))=
    (4:ℕ) • (w i+w i+act (m:k) g (w i)+act (m:k) g (act (m:k) g (w i)))
  have he:∀i,act (m:k) g (w i)=w (i+(t g).toAdd):=hc g
  rw [he,he,sub_neg_eq_add,sub_neg_eq_add,add_assoc i]

theorem four_paid (hg:cyclo 2 g) (hi:∀σ∈inertia,t σ=1)
    (hc:Shift t ((2:ℕ)^e • d)) :
    four (t g).toAdd d∈paid m (clock t) h e:=by
  constructor
  · apply (scaled t _ _).mp
    rw [four_mark hc]
    exact shifted_mark g hc
  · intro K ε s i
    rw [←Pi.smul_apply,four_mark hc]
    apply small_mark s hg
    intro σ hσ
    rw [hc,hi σ hσ]
    simp

theorem turned (hh:e+(n+1)≤h) (hc:Shift t ((2:ℕ)^e • d))
    (ih:∀{w:Index h→Geom (m:k)}, Shift t ((2:ℕ)^e • w) →
      (2:ℕ)^(4*n) • paint (m:k) (clock t) h n w∈Native m (clock t) h n e)
    (a:Index h) :
    (2:ℕ)^(4*n) • paint (m:k) (clock t) h (n+1) (pull a d-d)∈
      Native m (clock t) h (n+1) e:=by
  rw [←ZMod.natCast_zmod_val a]
  induction a.val with
  | zero =>
    have hu:pull (0:Index h) d=d:=by
      funext i
      change d (i-0)=d i
      rw [sub_zero]
    rw [Nat.cast_zero,hu,sub_self,map_zero,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ u hu =>
    have he:pull ((u+1:ℕ):Index h) d-d=diff (pull (u:Index h) d)+(pull (u:Index h) d-d):=by
      unfold diff
      rw [sub_add_sub_cancel]
      congr 1
      funext i
      change d (i-((u+1:ℕ):Index h))=d (i-1-(u:Index h))
      rw [Nat.cast_add,Nat.cast_one,add_comm (u:Index h),sub_add_eq_sub_sub]
    have hx:=shift_pull hc (u:Index h)
    rw [he,map_add,smul_add,paint_diff hh ((scaled t _ _).mp hx)]
    exact AddSubgroup.add_mem _ (Native.rise m (clock t) hh (ih hx)) hu

theorem overhead (hg:cyclo 2 g) (hi:∀σ∈inertia,t σ=1)
    (hh:e+n≤h) (hc:Shift t ((2:ℕ)^e • d)) :
    (2:ℕ)^(4*n) • paint (m:k) (clock t) h n d∈Native m (clock t) h n e:=by
  induction n generalizing d with
  | zero =>
    have he:paint (m:k) (clock t) h 0 d=0:=by
      funext σ j
      exact read_limit _ (Nat.zero_le j)
    rw [he,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    let P:=paint (m:k) (clock t) h (n+1)
    let N:=Native m (clock t) h (n+1) e
    let a:=(t g).toAdd
    have ht:=turned hh hc (fun {_} hx=>ih (by omega) hx)
    have hp:P (four a d)∈N:=⟨four a d,four_paid hg hi hc,rfl⟩
    have hs:(2:ℕ)^(4*n) • P (four a d)∈N:=N.nsmul_mem hp _
    have hv:(2:ℕ)^(4*n) • P ((pull (-a) d-d)+(pull (-(a+a)) d-d))∈N:=by
      rw [map_add,smul_add]
      exact N.add_mem (ht _) (ht _)
    have hw:four a d=(4:ℕ) • ((pull (-a) d-d)+(pull (-(a+a)) d-d))+(16:ℕ) • d:=by
      unfold four
      abel
    rw [hw,map_add,map_nsmul,map_nsmul,smul_add,smul_comm ((2:ℕ)^(4*n)) (4:ℕ)] at hs
    rw [show 4*(n+1)=4*n+4 by omega,pow_add,mul_smul]
    have hb:=N.sub_mem hs (N.nsmul_mem hv 4)
    rw [add_sub_cancel_left] at hb
    exact hb


local notation "C" => ℂ_[2]
variable {t':G→*Multiplicative (Index h)} {Z:Points (m:C)→+C}
variable {V:Index h→Geom (m:k)} {x:L} {c:Index h→k}

theorem counter_shift (hu:∀σ,t' σ=(t σ)⁻¹) (hs:Shift t V) :
    Shift t' (fun i=>V (-i)):=by
  intro σ i
  rw [hs,hu]
  change V (-i+(t σ).toAdd)=V (-(i+(-(t σ).toAdd)))
  rw [neg_add,neg_neg]

theorem counter_weave (g:G) (x:L) (n:ℕ) (a:Index h) (c:Index h→k) (i:Index h) :
    weave g x n (-a) (fun j=>c (-j)) i=weave g x n a c (-i):=by
  unfold weave
  congr 1
  funext j
  simp only [smul_neg,neg_neg,neg_add,sub_eq_add_neg]

theorem counter_bill (hu:∀σ,t' σ=(t σ)⁻¹)
    (hb:Billed (m:=m) g x h t Z V c) :
    Billed (m:=m) g x h t' Z (fun i=>V (-i)) (fun i=>c (-i)):=by
  intro i
  rw [hu]
  change toC (weave g x (2^h) (-(t g).toAdd) (fun j=>c (-j)) i)=_
  rw [counter_weave]
  exact hb (-i)

theorem counter_paid (hg:cyclo 2 g) (hi:∀σ∈inertia,t σ=1)
    (hu:∀σ,t' σ=(t σ)⁻¹) (hs:Shift t V)
    (hd:(2:ℕ)^e • d=mark g ∘ (fun i=>V (-i))) :
    d∈paid m (clock t') h e:=by
  constructor
  · apply (scaled t' _ _).mp
    rw [hd]
    exact shifted_mark g (counter_shift hu hs)
  · intro K ε s i
    rw [←Pi.smul_apply,hd]
    apply small_mark s hg
    intro σ hσ
    rw [hs,hi σ hσ]
    simp

#print axioms counter_shift
#print axioms counter_weave
#print axioms counter_bill
#print axioms counter_paid

#print axioms shift_pull
#print axioms four_mark
#print axioms four_paid
#print axioms turned
#print axioms overhead
end DotsCT.Bank.FiniteRow
end