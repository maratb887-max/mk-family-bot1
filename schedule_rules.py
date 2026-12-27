"""Aktobe local times, restaurant-specific service hours, whole-minute quotes."""
from datetime import timedelta
import re
import os
from catalog import REST

def earliest(now, minutes=60):
    target=now+timedelta(minutes=minutes)
    return target.replace(second=0,microsecond=0)+timedelta(minutes=int(bool(target.second or target.microsecond)))

def common_hours():
    return os.getenv("DELIVERY_HOURS_MODE", "common").lower() == "common"

def delivery_window(now,at,names=()):
    if at < now+timedelta(minutes=60): return False
    if common_hours():
        if not (now.hour>=10 and at.date()==now.date() and at.hour>=10): return False
    names=tuple(names)
    return all(REST[name].available(now,at) for name in names) if names else any(r.available(now,at) for r in REST.values())

def possible(now,names,delivery=True):
    at=earliest(now)
    return delivery_window(now,at,names) if delivery else all(REST[name].available(now,at) for name in names)

def hours(s):
    return s.say("Доставка с 10:00 до 24:00.","Жеткізу 10:00–24:00.") if common_hours() else s.say("Доставка по графику выбранного ресторана. Заказ и доставка в пределах одного рабочего интервала.","Жеткізу таңдалған мейрамхананың жұмыс кестесіне сай. Тапсырыс пен жеткізу бір жұмыс аралығында.")

def unavailable(s,now,names):
    s.pending.clear()
    s.method=s.zone=s.address=s.payment=s.requested_time=""
    s.requested_at=None
    s.extra=None
    s.stage="method"
    s.quick_replies=[s.say("Новый заказ","Жаңа тапсырыс")]
    if possible(now,names,False):
        s.quick_replies.insert(0,s.say("Самовывоз","Алып кету"))
        return hours(s)+s.say(" Доставка недоступна, нужно минимум 60 минут. Возможен самовывоз."," Жеткізу қолжетімсіз, кемінде 60 минут қажет. Өзіңіз алып кете аласыз.")
    return s.say("Ресторан закрыт или не успеет за 60 минут. Заказ не отправлен. Выберите другой ресторан.","Мейрамхана жабық немесе 60 минутта үлгермейді. Тапсырыс жіберілмеді. Басқа мейрамхана таңдаңыз.")

def relative(raw,t,now):
    if ':' in raw:return raw
    m=re.search(r'\bчерез (\d{1,3}) (мин\w*|час\w*)\b|\b(\d{1,3}) (минут\w*|сагат\w*) кей\w*',t)
    if m:
        minutes=int(m[1] or m[3])*(1 if (m[2] or m[4]).startswith('мин') else 60)
    elif re.search(r'\b(через час|бир сагаттан кейин)\b',t):minutes=60
    else:return raw
    if minutes<60:return raw
    target=earliest(now,minutes)
    if (target.date()-now.date()).days>1:return raw
    return raw+(" завтра " if target.date()!=now.date() else " ")+target.strftime("%H:%M")
