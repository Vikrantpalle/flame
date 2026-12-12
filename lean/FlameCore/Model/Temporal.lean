import FlameCore.Model.Rows

namespace FlameCore

inductive TruncUnit where | year | month | day | hour | minute | second

private def dayMicros : Nat := 86400000000

/-- Order dates and timestamps on one microsecond axis, including dates
outside the finite timestamp range and the shared infinities. -/
def dateCompareKey (d : PgDate) : Int :=
  if d == 0 then -1 else ((d.val : Int) - 1) * dayMicros

def timestampCompareKey (t : PgTimestamp) : Int :=
  if t == Fin.last _ then dateCompareKey (Fin.last _) else (t.val : Int) - 1

def dateMidnight (d : PgDate) : PgTimestamp :=
  if d.val == 0 then 0 else if d.val == 2147483495 then Fin.last _
  else Fin.ofNat' _ ((d.val - 1) * dayMicros + 1)

/-- Split a Julian day into March-based Gregorian years, then find the first
day of its calendar month/year. March-based years end on the leap day. -/
private def periodStart (day : Nat) (yearOnly : Bool) : Nat := Id.run do
  let z := (day : Int) - 1721120
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let month := (5 * doy + 2) / 153
  let monthStart := (153 * month + 2) / 5
  if !yearOnly then return ((day : Int) - doy + monthStart).toNat
  let y := era * 400 + yoe - (if month < 10 then 1 else 0)
  return (1721120 + 365*y + y/4 - y/100 + y/400 + 306).toNat

def truncateTime (unit : TruncUnit) (t : PgTimestamp) : PgTimestamp :=
  if t == 0 || t == Fin.last _ then t else
    let us := t.val - 1
    let start := match unit with
      | .year => periodStart (us / dayMicros) true * dayMicros
      | .month => periodStart (us / dayMicros) false * dayMicros
      | .day => us / dayMicros * dayMicros
      | .hour => us / 3600000000 * 3600000000
      | .minute => us / 60000000 * 60000000
      | .second => us / 1000000 * 1000000
    Fin.ofNat' _ (start + 1)

def shiftTime (delta : Int) (t : PgTimestamp) : PgTimestamp :=
  if t == 0 || t == Fin.last _ then t else Fin.ofNat' _ ((t.val : Int) + delta).toNat

end FlameCore
