module

public import J1J2.SeamRepair
public import J1J2.SeamOutput

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

open Lane

namespace Digits

variable {n : ℕ} {d : Digits n}


abbrev Directory := List (ℕ × ℕ)
abbrev CellFn := ℕ → ℕ → ℕ → ℤ

def lookup (q : ℕ) : Directory → Option ℕ
  | [] => none
  | (k,t)::l => if k = q then some t else lookup q l

def matched (g : Layout) (n : ℕ) (T : CellFn) (q t : ℕ) :=
  whole (fun i => whole (fun j => get g t (i*n+j) == T q i j) n) n

def Covered (g : Layout) (n : ℕ) (T : CellFn) (l : Directory) : Prop :=
  ∀ q t, lookup q l = some t →
    ∀ i j : Fin n, get g t (i.val*n+j.val) = T q i j

theorem no_entries (g : Layout) (n : ℕ) (T : CellFn) : Covered g n T [] := by
  simp [Covered,lookup]

theorem add_entry {g : Layout} {T : CellFn} {k a : ℕ} {l : Directory}
    (h : matched g n T k a) (hl : Covered g n T l) : Covered g n T ((k,a)::l) := by
  intro q t hq i j
  rw [lookup] at hq
  split at hq
  · rename_i e
    subst q
    obtain rfl := Option.some.inj hq
    exact beq_iff_eq.mp (from_whole (from_whole h i.isLt) j.isLt)
  exact hl q t hq i j

theorem Covered.append {g : Layout} {T : CellFn} {l k : Directory}
    (hl : Covered g n T l) (hk : Covered g n T k) : Covered g n T (l++k) := by
  have he (a : ℕ) (f : Directory) :
      lookup a (f++k) = (lookup a f).or (lookup a k) := by
    induction f with
    | nil => rfl
    | cons u f ih =>
      obtain ⟨p,q⟩ := u
      simp only [List.cons_append,lookup]
      split <;> simp [ih]
  intro a b h
  rw [he] at h
  cases hh : lookup a l with
  | none =>
    rw [hh] at h
    exact hk a b h
  | some c =>
    rw [hh] at h
    exact hl a b (hh.trans h)

structure Cache where
  fmt : Layout
  first : Directory
  second : Directory

structure Verified (d : Digits n) (c : Cache) : Prop where
  space : fits c.fmt (n*n)
  start : Covered c.fmt n d.left c.first
  stop : Covered c.fmt n d.right c.second

def simple (d : Digits n) (a b : ℕ) :=
  ∑ i : Fin n, ∑ j : Fin n, d.left a i j * d.right b i j

def product (d : Digits n) (c : Cache) (a b : ℕ) :=
  match lookup a c.first,lookup b c.second with
  | some u,some v => inner c.fmt (n*n) u v
  | _,_ => d.simple a b

theorem Verified.lookup_eq {c : Cache} (h : d.Verified c) (a b : ℕ) :
    d.product c a b = d.simple a b := by
  rw [product]
  split
  · rename_i u v hu hv
    rw [inner_eq h.space,flat,simple]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [h.start _ _ hu i j,h.stop _ _ hv i j]
  rfl

theorem Good.simple_eq (h : d.Good) (u v : Strand) :
    (d.simple (key u) (key v):ℝ) = (d.scale:ℝ)^5 *
      (front d.amps d.prob u * rear d.amps v).trace := by
  simp only [simple,Int.cast_sum,Int.cast_mul,h.left_eq,h.right_eq,Matrix.trace,diag_apply,
    Matrix.mul_apply,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def sample (d : Digits n) (c : Cache) (E : ℕ) : Input :=
  fun w => ((E:ℤ)-1)^4 * d.product c (key (restrictCol 0 w)) (key (restrictCol 1 w))

def measure (d : Digits n) (E : ℕ) : ℕ := E^4 * d.scale^5

theorem Verified.observed {c : Cache} (h : d.Verified c) (hd : d.Good)
    {E : ℕ} (he : 0 < E) :
    Observed (kept d.amps d.prob (shrink E)) (d.sample c E) (d.measure E) := by
  intro w
  rw [evaluate,sample,h.lookup_eq,← Complex.ofReal_intCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have he' : (0:ℝ) < E := by positivity
  rw [Int.cast_mul,hd.simple_eq,measure,shrink]
  push_cast
  field_simp

end Digits

end Seam

end FrustratedXXZ
